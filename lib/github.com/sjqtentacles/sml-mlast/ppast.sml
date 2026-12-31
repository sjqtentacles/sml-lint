(* ppast.sml - see ppast.sig.

   Two steps. `mark` decides where parentheses and `op` go and writes that into
   the tree; it follows the fixity directives exactly as the parser does. The
   printers after it write a marked tree down and decide nothing. *)

structure PpAst :> PPAST =
struct
  open Ast

  (* ---- literal / identifier helpers ---- *)

  fun pad3 n =
    let val s = Int.toString n
    in case String.size s of 1 => "00" ^ s | 2 => "0" ^ s | _ => s end

  fun escChar c =
    let val n = Char.ord c in
      if c = #"\"" then "\\\""
      else if c = #"\\" then "\\\\"
      else if c = #"\n" then "\\n"
      else if c = #"\t" then "\\t"
      else if n = 13 then "\\r"
      else if n >= 32 andalso n <= 126 then String.str c
      else "\\" ^ pad3 n
    end

  fun escStr s = String.concat (List.map escChar (String.explode s))

  fun isSymStart s =
    s <> "" andalso Char.contains "!%&$#+-/:<=>?@\\~`^|*" (String.sub (s, 0))

  fun tvseq [] = ""
    | tvseq [a] = a ^ " "
    | tvseq xs = "(" ^ String.concatWith ", " xs ^ ") "

  (* `(*` would open a comment, and `*)` is no token either *)
  fun paren s =
    let val n = String.size s
    in
      "(" ^ (if n > 0 andalso String.sub (s, 0) = #"*" then " " else "") ^ s
      ^ (if n > 0 andalso String.sub (s, n - 1) = #"*" then " " else "") ^ ")"
    end

  fun fmtLit l =
    case l of
        LInt s => s
      | LWord s => s
      | LReal s => s
      | LChar c => "#\"" ^ escStr c ^ "\""
      | LString s => "\"" ^ escStr s ^ "\""

  (* ---- fixity ---- *)

  datatype assoc = LeftA | RightA

  (* The infix identifiers at the point being marked, kept exactly as the
     parser keeps its table: directives update it, and `scoped` undoes them at
     the end of let / local / struct. *)
  val defaultFixity : (string * (int * assoc)) list =
    [ ("/", (7, LeftA)), ("*", (7, LeftA)), ("div", (7, LeftA)),
      ("mod", (7, LeftA)),
      ("+", (6, LeftA)), ("-", (6, LeftA)), ("^", (6, LeftA)),
      ("::", (5, RightA)), ("@", (5, RightA)),
      ("=", (4, LeftA)), ("<>", (4, LeftA)), ("<", (4, LeftA)),
      (">", (4, LeftA)), ("<=", (4, LeftA)), (">=", (4, LeftA)),
      (":=", (3, LeftA)), ("o", (3, LeftA)),
      ("before", (0, LeftA)) ]
  val fixityRef = ref defaultFixity

  fun lookupFix s =
    case List.find (fn (k, _) => k = s) (!fixityRef) of
        SOME (_, f) => SOME f
      | NONE => NONE
  fun isInfix s = Option.isSome (lookupFix s)

  fun nonfix' ids =
    fixityRef := List.filter (fn (k, _) => not (List.exists (fn y => y = k) ids))
                             (!fixityRef)
  fun infix' fix ids =
    (nonfix' ids; fixityRef := List.map (fn i => (i, fix)) ids @ !fixityRef)

  fun scoped f =
    let
      val saved = !fixityRef
      val r = f ()
    in fixityRef := saved; r end

  (* repeat the directives still in force after a declaration list *)
  fun redoFixity ds =
    List.app (fn d => case decNode d of
                          DInfix (p, ids) => infix' (p, LeftA) ids
                        | DInfixr (p, ids) => infix' (p, RightA) ids
                        | DNonfix ids => nonfix' ids
                        | DLocal (_, ds2) => redoFixity ds2
                        | _ => ()) ds

  (* ---- hints ---- *)

  type hints = { parens : span -> bool, hasOp : ident * span -> bool,
                 opIn : ident * span -> bool, pun : span -> bool }

  val noHints : hints =
    { parens = fn _ => false, hasOp = fn (s, _) => isSymStart s,
      opIn = fn (s, _) => isSymStart s, pun = fn _ => false }

  fun hints source : hints =
    let
      val toks = Vector.fromList (Lexer.tokenize source)
      val n = Vector.length toks
      fun tok i = if i < n then #1 (Vector.sub (toks, i)) else Token.EOF
      fun span i : span = #2 (Vector.sub (toks, i))

      (* the `)` of each `(` *)
      val shut = Array.array (n, ~1)
      fun pair (i, stack) =
        if i >= n then ()
        else
          case (tok i, stack) of
              (Token.LPAREN, _) => pair (i + 1, i :: stack)
            | (Token.RPAREN, j :: rest) => (Array.update (shut, j, i); pair (i + 1, rest))
            | _ => pair (i + 1, stack)
      val () = pair (0, [])

      fun less (a : pos, b : pos) =
        #line a < #line b orelse (#line a = #line b andalso #col a < #col b)
      (* the token that starts at `p` *)
      fun at (p : pos) =
        let
          fun go (lo, hi) =
            if lo >= hi then NONE
            else
              let
                val mid = (lo + hi) div 2
                val q = #lo (span mid)
              in
                if less (q, p) then go (mid + 1, hi)
                else if less (p, q) then go (lo, mid)
                else SOME mid
              end
        in go (0, n) end

      fun parens ({ lo, hi } : span) =
        case at lo of
            SOME i =>
              tok i = Token.LPAREN
              andalso (let val j = Array.sub (shut, i)
                       in j >= 0 andalso #hi (span j) = hi end)
          | NONE => false
      fun hasOp (_ : ident, { lo, ... } : span) =
        case at lo of
            SOME i =>
              let fun go i = if tok i = Token.LPAREN then go (i + 1) else tok i = Token.OP
              in go i end
          | NONE => false
      (* a label follows `{` or `,`; a pattern follows `=` *)
      fun pun ({ lo, ... } : span) =
        case at lo of
            SOME i =>
              i > 0
              andalso (tok (i - 1) = Token.LBRACE orelse tok (i - 1) = Token.COMMA)
              andalso tok (i + 1) <> Token.EQUALS
          | NONE => false
      fun opIn (name : ident, { lo, hi } : span) =
        case at lo of
            SOME i =>
              let
                fun go i =
                  i + 1 < n andalso less (#lo (span i), hi)
                  andalso ((tok i = Token.OP andalso tok (i + 1) = Token.ID name)
                           orelse go (i + 1))
              in go i end
          | NONE => false
    in { parens = parens, hasOp = hasOp, opIn = opIn, pun = pun } end

  (* ---- marking ---- *)

  datatype side = LeftS | RightS

  (* where an expression stands *)
  datatype ctx =
      Top                              (* nothing can take part of it away *)
    | Last                             (* the same, after the last `=>` of a match *)
    | Bar                              (* a `|`, `then`, `of`, ... may follow *)
    | Typed                            (* e : ty *)
    | HandleL                          (* e handle ... *)
    | AndL | AndR | OrL | OrR
    | Inf of int * assoc * side        (* operand of that infix operator *)
    | Head                             (* the function of an application *)
    | Atom                             (* an argument *)

  (* where a pattern stands *)
  datatype pctx =
      PTop
    | PAtom                            (* an argument *)
    | PInf of int * assoc * side
    | PTypedL                          (* p : ty *)
    | PAsR                             (* x as p *)

  (* Does an operand with operator `oper` need parentheses? This is exactly
     when the parser would read the text without them as another tree, so no
     pair is added that the source did not have. At equal precedence a left
     operand goes without if its own operator associates to the left, a right
     operand if the operator above it associates to the right. *)
  fun needInfix (p, a, side) oper =
    case lookupFix oper of
        NONE => true
      | SOME (q, b) =>
          not (q > p
               orelse (q = p
                       andalso (case side of
                                    LeftS => b = LeftA
                                  | RightS => a = RightA)))

  (* operands of an operator that is not infix here get parentheses *)
  fun sides oper =
    case lookupFix oper of
        SOME (p, a) => ((p, a, LeftS), (p, a, RightS))
      | NONE => ((10, LeftA, LeftS), (10, LeftA, RightS))

  fun need (c, n) =
    case n of
        EApp _ => (case c of Atom => true | _ => false)
      | EInfix (oper, _, _) =>
          (case c of Inf x => needInfix x oper | Atom => true | Head => true | _ => false)
      | ETyped _ =>
          (case c of Typed => true | Inf _ => true | Atom => true | Head => true
                   | _ => false)
      | EAndalso _ =>
          (case c of Typed => true | AndR => true | Inf _ => true | Atom => true
                   | Head => true | _ => false)
      | EOrelse _ =>
          (case c of Typed => true | AndL => true | AndR => true | OrR => true
                   | Inf _ => true | Atom => true | Head => true | _ => false)
      | ECase _ => (case c of Top => false | Last => false | _ => true)
      | EFn _ => (case c of Top => false | Last => false | _ => true)
      | EHandle _ => (case c of Top => false | Last => false | _ => true)
      | EIf _ => (case c of Top => false | Last => false | Bar => false | _ => true)
      | EWhile _ => (case c of Top => false | Last => false | Bar => false | _ => true)
      | ERaise _ => (case c of Top => false | Last => false | Bar => false | _ => true)
      | _ => false

  (* May it keep the parentheses that the source has? *)
  fun keeps (c, n) =
    let
      (* also before `handle` and `: ty`, which else seem to belong to the
         last operand alone *)
      fun operand () =
        case c of Inf _ => true | AndL => true | AndR => true | OrL => true
                | OrR => true | HandleL => true | Typed => true | _ => false
    in
      case n of
          ETyped _ => true
          (* as the other arms have them *)
        | ECase _ => (case c of Last => true | _ => false)
        | EFn _ => (case c of Last => true | _ => false)
        | EHandle _ => (case c of Last => true | _ => false)
        | EInfix _ => operand ()
        | EAndalso _ => operand ()
        | EOrelse _ => operand ()
          (* `a f b` may be an infix `f` that another file declares *)
        | EApp (f, _) =>
            (case expNode f of EApp _ => true | _ => false)
            andalso (case c of Inf _ => true | Head => true | _ => false)
        | _ => false
    end

  fun needPat (c, n) =
    case (c, n) of
        (PAtom, PCon _) => true
      | (PAtom, PInfix _) => true
      | (PAtom, PTyped _) => true
      | (PAtom, PAs _) => true
      | (PInf x, PInfix (oper, _, _)) => needInfix x oper
      | (PInf _, PTyped _) => true
      | (PInf _, PAs _) => true
      | (PTypedL, PTyped _) => true
      | (PTypedL, PAs _) => true
      | _ => false

  fun keepsPat (c, n) =
    case (c, n) of
        (_, PTyped _) => true
      | (PInf _, PInfix _) => true
      | (PAsR, PInfix _) => true
      | (PAsR, PCon _) => true
      | _ => false

  fun marker ({ parens, hasOp, opIn, pun } : hints) =
    let
      (* a name with no span of its own, bound by the declaration at `sp` *)
      fun bound sp s = if isInfix s orelse opIn (s, sp) then "op " ^ s else s
      fun named (s, sp) = if isInfix s orelse hasOp (s, sp) then "op " ^ s else s

      fun pat c ((n, sp) : pat) : pat =
        let
          val n' =
            case n of
                PWild => n
              | PLit _ => n
              | PVar s => PVar (named (s, sp))
              | PTuple ps => PTuple (List.map (pat PTop) ps)
              | PList ps => PList (List.map (pat PTop) ps)
              | PRecord (fs, flex) =>
                  PRecord (List.map (fn (l, p as (PVar v, psp)) =>
                                         if v = l andalso pun psp then (l, (PVar "", psp))
                                         else (l, pat PTop p)
                                      | (l, p) => (l, pat PTop p))
                                    fs,
                           flex)
              | PCon (k, p) => PCon (named (k, sp), pat PAtom p)
              | PInfix (oper, l, r) =>
                  let val (cl, cr) = sides oper
                  in PInfix (oper, pat (PInf cl) l, pat (PInf cr) r) end
              | PTyped (p, t) => PTyped (pat PTypedL p, t)
              | PAs (id, p) => PAs (named (id, sp), pat PAsR p)
        in
          if needPat (c, n) orelse (keepsPat (c, n) andalso parens sp)
          then (PTuple [(n', sp)], sp)
          else (n', sp)
        end

      fun exp c ((n, sp) : exp) : exp =
        let
          val n' =
            case n of
                ELit _ => n
              | ESelector _ => n
              | EVar s => EVar (named (s, sp))
              | ETuple es => ETuple (List.map (exp Top) es)
              | EList es => EList (List.map (exp Top) es)
              | ERecord fs => ERecord (List.map (fn (l, e) => (l, exp Top e)) fs)
              | ESeq es => ESeq (List.map (exp Top) es)
              | EApp (f, x) =>
                  let val f' = exp Head f
                  in EApp (f', exp Atom x) end
              | EInfix (oper, l, r) =>
                  let
                    val (cl, cr) = sides oper
                    val l' = exp (Inf cl) l
                  in EInfix (oper, l', exp (Inf cr) r) end
              | ETyped (e, t) => ETyped (exp Typed e, t)
              | EAndalso (l, r) =>
                  let val l' = exp AndL l in EAndalso (l', exp AndR r) end
              | EOrelse (l, r) =>
                  let val l' = exp OrL l in EOrelse (l', exp OrR r) end
              | EHandle (e, ms) =>
                  let val e' = exp HandleL e in EHandle (e', match ms) end
              | ERaise e => ERaise (exp Bar e)
              | EIf (a, b, d) =>
                  let
                    val a' = exp Bar a
                    val b' = exp Bar b
                  in EIf (a', b', exp Bar d) end
              | EWhile (a, b) =>
                  let val a' = exp Bar a in EWhile (a', exp Bar b) end
              | ECase (e, ms) =>
                  let val e' = exp Bar e in ECase (e', match ms) end
              | EFn ms => EFn (match ms)
              | ELet (ds, body) =>
                  scoped (fn () =>
                    let val ds' = decs ds
                    in
                      ELet (ds',
                            case body of
                                (ESeq (es as _ :: _ :: _), bsp) =>
                                  (ESeq (List.map (exp Top) es), bsp)
                              | _ => exp Top body)
                    end)
        in
          if need (c, n) orelse (keeps (c, n) andalso parens sp)
          then (ESeq [(n', sp)], sp)
          else (n', sp)
        end

      (* A body followed by `|` must not take in the next arm. The match as a
         whole is in parentheses wherever something could follow it. *)
      and match [] = []
        | match [(p, e)] = let val p' = pat PTop p in [(p', exp Last e)] end
        | match ((p, e) :: ms) =
            let
              val p' = pat PTop p
              val e' = exp Bar e
            in (p', e') :: match ms end

      and decs ds = List.map dec ds

      and dec ((n, sp) : dec) : dec =
        let
          val n' =
            case n of
                DVal (tvs, binds, isRec) =>
                  DVal (tvs,
                        List.map (fn (p, e) =>
                                     let val p' = pat PTop p in (p', exp Top e) end)
                                 binds,
                        isRec)
              | DFun (tvs, funs) =>
                  let
                    (* a body followed by `|` must not swallow the next clause *)
                    fun clause c { pats, ret, body } =
                      let val pats' = List.map (pat PAtom) pats
                      in { pats = pats', ret = ret, body = exp c body } end
                    fun clauses [] = []
                      | clauses [k] = [clause Last k]
                      | clauses (k :: ks) =
                          let val k' = clause Bar k in k' :: clauses ks end
                  in
                    DFun (tvs, List.map (fn (name, ks) => (bound sp name, clauses ks)) funs)
                  end
              | DDatatype (dbs, withs) =>
                  DDatatype
                    (List.map (fn { tyvars, name, cons } =>
                                  { tyvars = tyvars, name = name,
                                    cons = List.map (fn (k, t) => (bound sp k, t)) cons })
                              dbs,
                     withs)
              | DException ebs => DException (List.map (fn (k, t) => (bound sp k, t)) ebs)
              | DLocal (d1, d2) =>
                  let
                    val r = scoped (fn () =>
                      let val d1' = decs d1 in DLocal (d1', decs d2) end)
                  in redoFixity d2; r end
              | DInfix (p, ids) => (infix' (p, LeftA) ids; n)
              | DInfixr (p, ids) => (infix' (p, RightA) ids; n)
              | DNonfix ids => (nonfix' ids; n)
              | DStructure binds =>
                  DStructure (List.map (fn (nm, se) => (nm, strexp se)) binds)
              | DFunctor binds =>
                  DFunctor
                    (List.map (fn { name, arg, argSig, ascription, body } =>
                                  { name = name, arg = arg, argSig = argSig,
                                    ascription = ascription, body = strexp body })
                              binds)
              | _ => n
        in (n', sp) end

      and strexp se =
        case se of
            StrStruct ds => scoped (fn () => StrStruct (decs ds))
          | StrId _ => se
          | StrApp (f, se) => StrApp (f, strexp se)
          | StrLet (ds, se) =>
              scoped (fn () => let val ds' = decs ds in StrLet (ds', strexp se) end)
          | StrConstraint (se, sg, opq) => StrConstraint (strexp se, sg, opq)
    in
      { pat = pat PTop, exp = exp Top, dec = dec, decs = decs }
    end

  (* ---- the mutually-recursive printers, for marked trees ---- *)

  fun tyP t =
    case t of
        TyVar s => s
      | TyCon ([], c) => c
      | TyCon ([t1], c) => tyAtomP t1 ^ " " ^ c
      | TyCon (ts, c) => "(" ^ String.concatWith ", " (List.map tyP ts) ^ ") " ^ c
      | TyTuple ts => String.concatWith " * " (List.map tyStarP ts)
      | TyArrow (a, b) => tyArrLP a ^ " -> " ^ tyP b
      | TyRecord fs =>
          "{" ^ String.concatWith ", "
                  (List.map (fn (l, t) => l ^ " : " ^ tyP t) fs) ^ "}"
  and tyAtomP t =
    case t of TyArrow _ => "(" ^ tyP t ^ ")"
            | TyTuple _ => "(" ^ tyP t ^ ")"
            | _ => tyP t
  and tyStarP t =
    case t of TyArrow _ => "(" ^ tyP t ^ ")"
            | TyTuple _ => "(" ^ tyP t ^ ")"
            | _ => tyP t
  and tyArrLP t =
    case t of TyArrow _ => "(" ^ tyP t ^ ")" | _ => tyP t

  and patP pw =
    case patNode pw of
        PWild => "_"
      | PVar s => s
      | PLit l => fmtLit l
      | PTuple [] => "()"
      | PTuple ps => paren (String.concatWith ", " (List.map patP ps))
      | PList ps => "[" ^ String.concatWith ", " (List.map patP ps) ^ "]"
      | PRecord (fs, flex) =>
          "{" ^ String.concatWith ", "
                  (List.map (fn (l, (PVar "", _)) => l
                              | (l, p) => l ^ " = " ^ patP p) fs
                   @ (if flex then ["..."] else [])) ^ "}"
      | PCon (c, p) => c ^ " " ^ patP p
      | PInfix (oper, l, r) => patP l ^ " " ^ oper ^ " " ^ patP r
      | PTyped (p, t) => patP p ^ " : " ^ tyP t
      | PAs (id, p) => id ^ " as " ^ patP p

  and expP ind ew =
    case expNode ew of
        ELit l => fmtLit l
      | EVar s => s
      | ESelector s => "#" ^ s
      | ETuple [] => "()"
      | ETuple es => paren (String.concatWith ", " (List.map (expP ind) es))
      | EList es => "[" ^ String.concatWith ", " (List.map (expP ind) es) ^ "]"
      | ERecord fs =>
          "{" ^ String.concatWith ", "
                  (List.map (fn (l, e) => l ^ " = " ^ expP ind e) fs) ^ "}"
      | ESeq es => paren (seqP ind es)
      | EInfix (oper, l, r) => expP ind l ^ " " ^ oper ^ " " ^ expP ind r
      | ETyped (e, t) => expP ind e ^ " : " ^ tyP t
      | EAndalso (l, r) => expP ind l ^ " andalso " ^ expP ind r
      | EOrelse (l, r) => expP ind l ^ " orelse " ^ expP ind r
      | EApp (f, x) =>
          let
            val a = expP ind f
            val b = expP ind x
            (* !x and ~x, where that reads as the same two tokens *)
            val close =
              (a = "!" orelse a = "~")
              andalso (Char.isAlpha (String.sub (b, 0))
                       orelse Char.contains "([{" (String.sub (b, 0)))
          in if close then a ^ b else a ^ " " ^ b end
      | ERaise e => "raise " ^ expP ind e
      | EIf (c, t, f) =>
          "if " ^ expP ind c ^ " then " ^ expP ind t ^ " else " ^ expP ind f
      | EWhile (c, b) => "while " ^ expP ind c ^ " do " ^ expP ind b
      | ECase (e, ms) => "case " ^ expP ind e ^ " of " ^ matchP ind ms
      | EFn ms => "fn " ^ matchP ind ms
      | EHandle (e, ms) => expP ind e ^ " handle " ^ matchP ind ms
      | ELet (ds, body) =>
          "let\n" ^ decsP (ind ^ "  ") ds ^ "\n" ^ ind ^ "in\n"
          ^ ind ^ "  "
          ^ (case expNode body of
                 ESeq (es as _ :: _ :: _) => seqP (ind ^ "  ") es
               | _ => expP (ind ^ "  ") body)
          ^ "\n" ^ ind ^ "end"
  and seqP ind es = String.concatWith "; " (List.map (expP ind) es)
  and matchP ind ms =
    String.concatWith " | "
      (List.map (fn (p, e) => patP p ^ " => " ^ expP ind e) ms)

  and decsP ind ds = String.concatWith "\n" (List.map (decP ind) ds)
  and decP ind dw =
    case decNode dw of
        DVal (tvs, binds, isRec) =>
          ind ^ "val " ^ (if isRec then "rec " else "") ^ tvseq tvs
          ^ String.concatWith ("\n" ^ ind ^ "and ")
              (List.map (fn (p, e) => patP p ^ " = " ^ expP ind e) binds)
      | DFun (tvs, funs) =>
          ind ^ "fun " ^ tvseq tvs
          ^ String.concatWith ("\n" ^ ind ^ "and ") (List.map (funP ind) funs)
      | DType binds =>
          ind ^ "type " ^ String.concatWith " and "
              (List.map (fn (tvs, nm, t) => tvseq tvs ^ nm ^ " = " ^ tyP t) binds)
      | DDatatype (dbs, withs) =>
          ind ^ "datatype " ^ String.concatWith " and " (List.map datbindP dbs)
          ^ (if null withs then ""
             else "\n" ^ ind ^ "withtype " ^ String.concatWith " and "
                    (List.map (fn (tvs, nm, t) => tvseq tvs ^ nm ^ " = " ^ tyP t)
                              withs))
      | DException ebs =>
          ind ^ "exception " ^ String.concatWith " and " (List.map exbindP ebs)
      | DOpen ids => ind ^ "open " ^ String.concatWith " " ids
      | DLocal (d1, d2) =>
          ind ^ "local\n" ^ decsP (ind ^ "  ") d1 ^ "\n" ^ ind ^ "in\n"
          ^ decsP (ind ^ "  ") d2 ^ "\n" ^ ind ^ "end"
      | DInfix (p, ids) =>
          ind ^ "infix " ^ Int.toString p ^ " " ^ String.concatWith " " ids
      | DInfixr (p, ids) =>
          ind ^ "infixr " ^ Int.toString p ^ " " ^ String.concatWith " " ids
      | DNonfix ids => ind ^ "nonfix " ^ String.concatWith " " ids
      | DStructure binds =>
          ind ^ "structure "
          ^ String.concatWith ("\n" ^ ind ^ "and ")
              (List.map (fn (nm, se) => nm ^ " = " ^ strexpP ind se) binds)
      | DSignature binds =>
          ind ^ "signature "
          ^ String.concatWith ("\n" ^ ind ^ "and ")
              (List.map (fn (nm, se) => nm ^ " = " ^ sigexpP ind se) binds)
      | DFunctor binds =>
          ind ^ "functor "
          ^ String.concatWith ("\n" ^ ind ^ "and ") (List.map (fctbindP ind) binds)

  and funP ind (name, clauses) =
    String.concatWith " | "
      (List.map (fn { pats, ret, body } =>
                    name ^ " " ^ String.concatWith " " (List.map patP pats)
                    ^ (case ret of SOME t => " : " ^ tyP t | NONE => "")
                    ^ " = " ^ expP ind body)
                clauses)

  and datbindP { tyvars, name, cons } =
    tvseq tyvars ^ name ^ " = "
    ^ String.concatWith " | "
        (List.map (fn (c, NONE) => c
                    | (c, SOME t) => c ^ " of " ^ tyP t) cons)

  and exbindP (c, NONE) = c
    | exbindP (c, SOME t) = c ^ " of " ^ tyP t

  and fctbindP ind { name, arg, argSig, ascription, body } =
    name ^ " (" ^ arg ^ " : " ^ sigexpP ind argSig ^ ")"
    ^ (case ascription of
           SOME (opq, se) => (if opq then " :> " else " : ") ^ sigexpP ind se
         | NONE => "")
    ^ " = " ^ strexpP ind body

  and strexpP ind se =
    case se of
        StrStruct [] => "struct end"
      | StrStruct ds => "struct\n" ^ decsP (ind ^ "  ") ds ^ "\n" ^ ind ^ "end"
      | StrId s => s
      | StrApp (f, se) => f ^ " (" ^ strexpP ind se ^ ")"
      | StrLet (ds, se) =>
          "let\n" ^ decsP (ind ^ "  ") ds ^ "\n" ^ ind ^ "in\n"
          ^ ind ^ "  " ^ strexpP (ind ^ "  ") se ^ "\n" ^ ind ^ "end"
      | StrConstraint (se, sg, opq) =>
          strexpP ind se ^ (if opq then " :> " else " : ") ^ sigexpP ind sg

  and sigexpP ind sg =
    case sg of
        SigSig [] => "sig end"
      | SigSig sps => "sig\n" ^ specsP (ind ^ "  ") sps ^ "\n" ^ ind ^ "end"
      | SigId s => s
      | SigWhere (se, binds) =>
          sigexpP ind se
          ^ String.concat (List.map (fn (tvs, nm, t) =>
                " where type " ^ tvseq tvs ^ nm ^ " = " ^ tyP t) binds)

  and specsP ind sps = String.concatWith "\n" (List.map (specP ind) sps)
  and specP ind spw =
    case specNode spw of
        SpecVal binds =>
          ind ^ "val " ^ String.concatWith " and "
            (List.map (fn (v, t) => v ^ " : " ^ tyP t) binds)
      | SpecType binds =>
          ind ^ "type " ^ String.concatWith " and "
            (List.map (fn (tvs, nm) => tvseq tvs ^ nm) binds)
      | SpecEqtype binds =>
          ind ^ "eqtype " ^ String.concatWith " and "
            (List.map (fn (tvs, nm) => tvseq tvs ^ nm) binds)
      | SpecTypeDef binds =>
          ind ^ "type " ^ String.concatWith " and "
            (List.map (fn (tvs, nm, t) => tvseq tvs ^ nm ^ " = " ^ tyP t) binds)
      | SpecDatatype dbs =>
          ind ^ "datatype " ^ String.concatWith " and " (List.map datbindP dbs)
      | SpecException ebs =>
          ind ^ "exception " ^ String.concatWith " and " (List.map exbindP ebs)
      | SpecStructure binds =>
          ind ^ "structure "
          ^ String.concatWith ("\n" ^ ind ^ "and ")
              (List.map (fn (nm, se) => nm ^ " : " ^ sigexpP ind se) binds)
      | SpecInclude se => ind ^ "include " ^ sigexpP ind se

  (* ---- public entry points ---- *)

  (* each call starts from the Basis fixities *)
  fun fresh f x = (fixityRef := defaultFixity; f x)

  fun mark h ds = fresh (#decs (marker h)) ds
  fun ppMarked ds = decsP "" ds

  fun ppTy t = tyP t
  fun ppPat p = patP (fresh (#pat (marker noHints)) p)
  fun ppExp e = expP "" (fresh (#exp (marker noHints)) e)
  fun ppDec d = decP "" (fresh (#dec (marker noHints)) d)
  fun ppProgram ds = ppMarked (mark noHints ds)
end

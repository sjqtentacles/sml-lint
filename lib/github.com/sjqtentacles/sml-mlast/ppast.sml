(* ppast.sml - see ppast.sig.

   Spans are IGNORED here: every wrapped node (exp/pat/dec/spec) is inspected
   via its node projection, so the rendered text depends only on the tree and
   the parse->pp round trip stays idempotent. *)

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

  (* Alphanumeric identifiers that are infix at the point being printed. It is
     maintained exactly as the parser maintains its fixity table: directives
     update it, and `scoped` undoes them at the end of let / local / struct. *)
  val defaultInfixes = ["div", "mod", "o", "before"]
  val infixesRef = ref defaultInfixes

  fun nonfix' ids =
    infixesRef := List.filter (fn x => not (List.exists (fn y => y = x) ids))
                              (!infixesRef)
  fun infix' ids = (nonfix' ids; infixesRef := ids @ !infixesRef)

  fun scoped f =
    let
      val saved = !infixesRef
      val r = f ()
    in infixesRef := saved; r end

  (* repeat the directives still in force after a declaration list *)
  fun redoFixity ds =
    List.app (fn d => case decNode d of
                          DInfix (_, ids) => infix' ids
                        | DInfixr (_, ids) => infix' ids
                        | DNonfix ids => nonfix' ids
                        | DLocal (_, ds2) => redoFixity ds2
                        | _ => ()) ds

  fun infixName s =
    isSymStart s orelse List.exists (fn x => x = s) (!infixesRef)

  (* `op`-prefix an infix identifier used in value/binding position. Symbolic
     names always get it: `op` is legal, and redundant, on a nonfix name. *)
  fun ppVar s = if infixName s then "op " ^ s else s

  fun bare (s : string) = s

  fun tvseq [] = ""
    | tvseq [a] = a ^ " "
    | tvseq xs = "(" ^ String.concatWith ", " xs ^ ") "

  fun fmtLit l =
    case l of
        LInt s => s
      | LWord s => s
      | LReal s => s
      | LChar c => "#\"" ^ escStr c ^ "\""
      | LString s => "\"" ^ escStr s ^ "\""

  (* atomicity tests operate on the bare node (span ignored) *)
  fun isAtomExp e =
    case e of
        ELit _ => true | EVar _ => true | ESelector _ => true
      | ETuple _ => true | EList _ => true | ERecord _ => true | ESeq _ => true
      | ELet _ => true | EInfix _ => true | ETyped _ => true
      | EAndalso _ => true | EOrelse _ => true
      | _ => false

  fun isAtomPat p =
    case p of
        PWild => true | PVar _ => true | PLit _ => true
      | PTuple _ => true | PList _ => true | PRecord _ => true
      | PInfix _ => true | PTyped _ => true
      | _ => false

  (* ---- the mutually-recursive printers ---- *)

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
      | PVar s => ppVar s
      | PLit l => fmtLit l
      | PTuple [] => "()"
      | PTuple ps => "(" ^ String.concatWith ", " (List.map patP ps) ^ ")"
      | PList ps => "[" ^ String.concatWith ", " (List.map patP ps) ^ "]"
      | PRecord (fs, flex) =>
          "{" ^ String.concatWith ", "
                  (List.map (fn (l, p) => l ^ " = " ^ patP p) fs
                   @ (if flex then ["..."] else [])) ^ "}"
      | PCon (c, p) => ppVar c ^ " " ^ patAtomP p
      | PInfix (oper, l, r) =>
          "(" ^ patOpndP l ^ " " ^ oper ^ " " ^ patOpndP r ^ ")"
      | PTyped (p, t) => "(" ^ patOpndP p ^ " : " ^ tyP t ^ ")"
      | PAs (id, p) => ppVar id ^ " as " ^ patAtomP p
  and patAtomP pw = if isAtomPat (patNode pw) then patP pw else "(" ^ patP pw ^ ")"
  (* `as` binds loosest, so it needs parentheses under an infix or `:` *)
  and patOpndP pw = case patNode pw of PAs _ => "(" ^ patP pw ^ ")" | _ => patP pw

  and expP ind ew =
    case expNode ew of
        ELit l => fmtLit l
      | EVar s => ppVar s
      | ESelector s => "#" ^ s
      | ETuple [] => "()"
      | ETuple es => "(" ^ String.concatWith ", " (List.map (expP ind) es) ^ ")"
      | EList es => "[" ^ String.concatWith ", " (List.map (expP ind) es) ^ "]"
      | ERecord fs =>
          "{" ^ String.concatWith ", "
                  (List.map (fn (l, e) => l ^ " = " ^ expP ind e) fs) ^ "}"
      | ESeq es => "(" ^ String.concatWith "; " (List.map (expP ind) es) ^ ")"
      | EInfix (oper, l, r) =>
          "(" ^ protP ind l ^ " " ^ oper ^ " " ^ protP ind r ^ ")"
      | ETyped (e, t) => "(" ^ protP ind e ^ " : " ^ tyP t ^ ")"
      | EAndalso (l, r) => "(" ^ protP ind l ^ " andalso " ^ protP ind r ^ ")"
      | EOrelse (l, r) => "(" ^ protP ind l ^ " orelse " ^ protP ind r ^ ")"
      | EApp _ => appP ind ew
      | ERaise e => "raise " ^ barP ind e
      | EIf (c, t, f) =>
          "if " ^ barP ind c ^ " then " ^ barP ind t ^ " else " ^ barP ind f
      | EWhile (c, b) => "while " ^ barP ind c ^ " do " ^ barP ind b
      | ECase (e, ms) => "case " ^ expP ind e ^ " of " ^ matchP ind ms
      | EFn ms => "fn " ^ matchP ind ms
      | EHandle (e, ms) => protP ind e ^ " handle " ^ matchP ind ms
      | ELet (ds, body) => scoped (fn () =>
          "let\n" ^ decsP (ind ^ "  ") ds ^ "\n" ^ ind ^ "in\n"
          ^ ind ^ "  " ^ expP (ind ^ "  ") body ^ "\n" ^ ind ^ "end")
  and atomP ind ew = if isAtomExp (expNode ew) then expP ind ew
                     else "(" ^ expP ind ew ^ ")"
  and barP ind ew =
    case expNode ew of
        ECase _ => "(" ^ expP ind ew ^ ")"
      | EFn _ => "(" ^ expP ind ew ^ ")"
      | EHandle _ => "(" ^ expP ind ew ^ ")"
      | _ => expP ind ew
  (* operand of an infix, `:`, andalso, orelse or handle *)
  and protP ind ew =
    case expNode ew of
        EIf _ => "(" ^ expP ind ew ^ ")"
      | EWhile _ => "(" ^ expP ind ew ^ ")"
      | ECase _ => "(" ^ expP ind ew ^ ")"
      | EFn _ => "(" ^ expP ind ew ^ ")"
      | ERaise _ => "(" ^ expP ind ew ^ ")"
      | EHandle _ => "(" ^ expP ind ew ^ ")"
      | _ => expP ind ew
  and appP ind ew =
    case expNode ew of
        EApp (f, x) => appP ind f ^ " " ^ atomP ind x
      | _ => atomP ind ew
  and matchP ind ms =
    String.concatWith " | "
      (List.map (fn (p, e) => patP p ^ " => " ^ barP ind e) ms)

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
          ind ^ "datatype " ^ String.concatWith " and " (List.map (datbindP ppVar) dbs)
          ^ (if null withs then ""
             else "\n" ^ ind ^ "withtype " ^ String.concatWith " and "
                    (List.map (fn (tvs, nm, t) => tvseq tvs ^ nm ^ " = " ^ tyP t)
                              withs))
      | DException ebs =>
          ind ^ "exception " ^ String.concatWith " and " (List.map (exbindP ppVar) ebs)
      | DOpen ids => ind ^ "open " ^ String.concatWith " " ids
      | DLocal (d1, d2) =>
          let
            val text = scoped (fn () =>
              ind ^ "local\n" ^ decsP (ind ^ "  ") d1 ^ "\n" ^ ind ^ "in\n"
              ^ decsP (ind ^ "  ") d2 ^ "\n" ^ ind ^ "end")
          in redoFixity d2; text end
      | DInfix (p, ids) =>
          (infix' ids;
           ind ^ "infix " ^ Int.toString p ^ " " ^ String.concatWith " " ids)
      | DInfixr (p, ids) =>
          (infix' ids;
           ind ^ "infixr " ^ Int.toString p ^ " " ^ String.concatWith " " ids)
      | DNonfix ids =>
          (nonfix' ids; ind ^ "nonfix " ^ String.concatWith " " ids)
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
    let
      fun clauseP bodyP {pats, ret, body} =
        ppVar name ^ " " ^ String.concatWith " " (List.map patAtomP pats)
        ^ (case ret of SOME t => " : " ^ tyP t | NONE => "")
        ^ " = " ^ bodyP ind body
      (* a body followed by `|` must not swallow the next clause *)
      fun go [] = []
        | go [c] = [clauseP expP c]
        | go (c :: cs) = let val s = clauseP barP c in s :: go cs end
    in String.concatWith " | " (go clauses) end

  (* `vid` prints a bound constructor: `ppVar` in a declaration; the bare name
     in a specification, where the grammar has no `op` *)
  and datbindP vid {tyvars, name, cons} =
    tvseq tyvars ^ name ^ " = "
    ^ String.concatWith " | "
        (List.map (fn (c, NONE) => vid c
                    | (c, SOME t) => vid c ^ " of " ^ tyP t) cons)

  and exbindP vid (c, NONE) = vid c
    | exbindP vid (c, SOME t) = vid c ^ " of " ^ tyP t

  and fctbindP ind {name, arg, argSig, ascription, body} =
    name ^ " (" ^ arg ^ " : " ^ sigexpP ind argSig ^ ")"
    ^ (case ascription of
           SOME (opq, se) => (if opq then " :> " else " : ") ^ sigexpP ind se
         | NONE => "")
    ^ " = " ^ strexpP ind body

  and strexpP ind se =
    case se of
        StrStruct [] => "struct end"
      | StrStruct ds => scoped (fn () =>
          "struct\n" ^ decsP (ind ^ "  ") ds ^ "\n" ^ ind ^ "end")
      | StrId s => s
      | StrApp (f, se) => f ^ " (" ^ strexpP ind se ^ ")"
      | StrLet (ds, se) => scoped (fn () =>
          "let\n" ^ decsP (ind ^ "  ") ds ^ "\n" ^ ind ^ "in\n"
          ^ ind ^ "  " ^ strexpP (ind ^ "  ") se ^ "\n" ^ ind ^ "end")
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
          ind ^ "datatype " ^ String.concatWith " and " (List.map (datbindP bare) dbs)
      | SpecException ebs =>
          ind ^ "exception " ^ String.concatWith " and " (List.map (exbindP bare) ebs)
      | SpecStructure binds =>
          ind ^ "structure "
          ^ String.concatWith ("\n" ^ ind ^ "and ")
              (List.map (fn (nm, se) => nm ^ " : " ^ sigexpP ind se) binds)
      | SpecInclude se => ind ^ "include " ^ sigexpP ind se

  (* ---- public entry points ---- *)

  (* each call starts from the Basis fixities *)
  fun fresh f x = (infixesRef := defaultInfixes; f x)

  fun ppTy t = tyP t
  val ppPat = fresh patP
  val ppExp = fresh (expP "")
  val ppDec = fresh (decP "")
  val ppProgram = fresh (decsP "")
end

(* lint.sml - see lint.sig.

   A pure, deterministic syntax/scope-level linter over the positioned sml-mlast
   AST plus the lexical token stream. No type inference, no I/O, no mutation of
   inputs. Every rule is best-effort but tuned for HIGH PRECISION: when a fact
   cannot be established from the parse tree alone, the rule stays silent rather
   than emitting a false positive. *)

structure Lint :> LINT =
struct
  open Ast

  type pos  = Pos.pos
  type span = Pos.span

  datatype severity = Error | Warning | Hint

  type diagnostic =
    { span : span, severity : severity, rule : string
    , message : string, fix : string option }

  exception Parse of string

  val rules =
    ["unused", "shadow", "dead-open", "nonexhaustive", "redundant-parens",
     "naming"]

  fun severityToString Error   = "error"
    | severityToString Warning = "warning"
    | severityToString Hint    = "hint"

  fun diagToString (d : diagnostic) =
    Pos.spanToString (#span d) ^ " [" ^ severityToString (#severity d) ^ "] "
    ^ #rule d ^ ": " ^ #message d

  (* ----------------------------------------------------------------- *)
  (* small utilities                                                   *)
  (* ----------------------------------------------------------------- *)

  fun elem (x, xs) = List.exists (fn y => y = x) xs
  fun dedup xs = List.foldr (fn (x, a) => if elem (x, a) then a else x :: a) [] xs

  fun firstChar s = if s = "" then NONE else SOME (String.sub (s, 0))
  fun startsUpperAlpha s =
    case firstChar s of SOME c => Char.isUpper c | NONE => false
  fun startsLowerAlpha s =
    case firstChar s of SOME c => Char.isLower c | NONE => false
  fun startsUnderscore s = String.isPrefix "_" s

  fun dotIndex s =
    let
      val n = String.size s
      fun go i = if i >= n then NONE
                 else if String.sub (s, i) = #"." then SOME i
                 else go (i + 1)
    in go 0 end
  fun isQualified s = Option.isSome (dotIndex s)
  fun qualHead s =
    case dotIndex s of SOME i => String.substring (s, 0, i) | NONE => s

  (* Bare identifiers that no structure can export, because the Definition
     forbids rebinding them. Every other name, `length` or `+` included, may
     come from an `open`. *)
  val fixedIds = ["=", "true", "false", "nil", "::", "ref"]

  val builtinCons =
    ["true", "false", "nil", "NONE", "SOME", "LESS", "EQUAL", "GREATER",
     "ref", "::"]

  (* ----------------------------------------------------------------- *)
  (* deep collectors: every dec node, and every exp node paired with    *)
  (* the datatypes in scope there (innermost first)                    *)
  (* ----------------------------------------------------------------- *)

  fun caExp env (e, (ds, es)) =
    let
      val es = (e, env) :: es
      val acc = (ds, es)
    in
      case expNode e of
        ELit _ => acc
      | EVar _ => acc
      | ESelector _ => acc
      | ETuple xs => caList env (xs, acc)
      | EList xs => caList env (xs, acc)
      | ERecord fs => caList env (List.map #2 fs, acc)
      | ESeq xs => caList env (xs, acc)
      | EApp (a, b) => caExp env (b, caExp env (a, acc))
      | EInfix (_, a, b) => caExp env (b, caExp env (a, acc))
      | ETyped (a, _) => caExp env (a, acc)
      | EAndalso (a, b) => caExp env (b, caExp env (a, acc))
      | EOrelse (a, b) => caExp env (b, caExp env (a, acc))
      | EHandle (a, ms) => caArms env (ms, caExp env (a, acc))
      | ERaise a => caExp env (a, acc)
      | EIf (a, b, c) => caExp env (c, caExp env (b, caExp env (a, acc)))
      | EWhile (a, b) => caExp env (b, caExp env (a, acc))
      | ECase (a, ms) => caArms env (ms, caExp env (a, acc))
      | EFn ms => caArms env (ms, acc)
      | ELet (decs, b) =>
          let val (env', acc) = caDecs env (decs, acc) in caExp env' (b, acc) end
    end
  and caList env (xs, acc) = List.foldl (caExp env) acc xs
  and caArms env (ms, acc) = List.foldl (fn ((_, e), a) => caExp env (e, a)) acc ms
  (* declarations also return the scope that follows them *)
  and caDec env (d, (ds, es)) =
    let
      val ds = d :: ds
      val acc = (ds, es)
    in
      case decNode d of
        DVal (_, binds, _) =>
          (env, List.foldl (fn ((_, e), a) => caExp env (e, a)) acc binds)
      | DFun (_, funs) =>
          (env,
           List.foldl
             (fn ((_, cls), a) =>
                List.foldl (fn ({body, ...}, a2) => caExp env (body, a2)) a cls)
             acc funs)
      | DDatatype (dbs, _) =>
          (List.foldl (fn (db, e) => (#name db, List.map #1 (#cons db)) :: e)
                      env dbs, acc)
      | DLocal (d1, d2) =>
          let
            val (env1, acc) = caDecs env (d1, acc)
            val (env2, acc) = caDecs env1 (d2, acc)
            (* only what d2 added is visible after the `end` *)
            val added = List.take (env2, List.length env2 - List.length env1)
          in (added @ env, acc) end
      | DStructure binds =>
          (env, List.foldl (fn ((_, se), a) => caStr env (se, a)) acc binds)
      | DFunctor binds =>
          (env, List.foldl (fn (fb, a) => caStr env (#body fb, a)) acc binds)
      | _ => (env, acc)
    end
  and caDecs env (decs, acc) =
    List.foldl (fn (d, (env, acc)) => caDec env (d, acc)) (env, acc) decs
  and caStr env (se, acc) =
    case se of
      StrStruct decs => #2 (caDecs env (decs, acc))
    | StrLet (decs, se') =>
        let val (env', acc) = caDecs env (decs, acc) in caStr env' (se', acc) end
    | StrConstraint (se', _, _) => caStr env (se', acc)
    | _ => acc

  fun collectAll prog = #2 (caDecs [] (prog, ([], [])))

  (* constructor names, gathered from the whole file *)
  fun datatypeInfo allDecs =
    let
      fun ofDec (d, cons) =
        case decNode d of
          DDatatype (dbs, _) =>
            List.concat (List.map (fn db => List.map #1 (#cons db)) dbs) @ cons
        | DException ebs => List.map #1 ebs @ cons
        | _ => cons
    in { conSet = dedup (builtinCons @ List.foldl ofDec [] allDecs) } end

  (* ----------------------------------------------------------------- *)
  (* where to report                                                   *)
  (* ----------------------------------------------------------------- *)

  (* A parenthesised phrase is the node of what is inside, with a span that
     includes the parentheses. A `locate` gives the span without them: of the
     variable of a PVar or PAs, and of an EFn or ECase. *)
  type locate = { var : pat -> span, match : exp -> span }

  (* From the tree alone. The phrase ends where its last part `inner` does, so
     what follows that is the closing parentheses; this assumes that they, and
     the opening ones, have no space or comment between them. *)
  val fromTree : locate =
    let
      fun strip ({ lo, hi } : span, k) : span =
        { lo = { line = #line lo, col = #col lo + k },
          hi = { line = #line hi, col = #col hi - k } }
      fun closers ({ hi, ... } : span, { hi = inner, ... } : span) =
        if #line hi = #line inner then #col hi - #col inner else 0
      fun var p =
        case patNode p of
          PAs (v, inner) =>
            let val { lo as { line, col }, ... } =
                  strip (patSpan p, closers (patSpan p, patSpan inner))
            in { lo = lo, hi = { line = line, col = col + String.size v } } end
        | PVar v =>
            let val sp as { lo, hi } = patSpan p
            in (* `(v)`; a wider one may be `op v` *)
              if #line lo = #line hi andalso #col hi - #col lo = String.size v + 2
              then strip (sp, 1) else sp
            end
        | _ => patSpan p
      fun match e =
        let
          fun upTo arms =
            strip (expSpan e, closers (expSpan e, expSpan (#2 (List.last arms))))
        in case expNode e of
             EFn arms => upTo arms
           | ECase (_, arms) => upTo arms
           | _ => expSpan e
        end
    in { var = var, match = match } end

  (* Exactly, from the tokens the tree was parsed from. *)
  fun fromTokens (ptokens : Lexer.ptoken list) : locate =
    let
      val toks = Vector.fromList ptokens
      fun tk i = #1 (Vector.sub (toks, i))
      fun sp i = #2 (Vector.sub (toks, i))
      fun before' (a : pos, b : pos) =
        #line a < #line b orelse (#line a = #line b andalso #col a < #col b)
      (* index of the first token at or after a position *)
      fun indexAt p =
        let
          fun search (lo, hi) =
            if lo >= hi then lo
            else
              let val mid = (lo + hi) div 2
              in if before' (#lo (sp mid), p) then search (mid + 1, hi)
                 else search (lo, mid) end
        in search (0, Vector.length toks) end
      fun skipParens i = if tk i = Token.LPAREN then skipParens (i + 1) else i
      fun strip ({ lo, hi } : span) : span =
        let
          val first = indexAt lo
          val inner = skipParens first
        in { lo = #lo (sp inner), hi = #hi (sp (indexAt hi - 1 - (inner - first))) }
        end
      fun var p =
        case patNode p of
          PAs _ =>
            let val i = skipParens (indexAt (#lo (patSpan p)))
            in sp (if tk i = Token.OP then i + 1 else i) end
        | _ => strip (patSpan p)
    in { var = var, match = strip o expSpan } end

  (* ----------------------------------------------------------------- *)
  (* binding-variable extraction from patterns                         *)
  (* ----------------------------------------------------------------- *)

  (* The value variables a pattern binds, EXCLUDING anything that is (or might
     be) a constructor: known constructors, and - conservatively - any
     capitalised name (these are almost always nullary constructors, possibly
     imported, and treating them as bindings would risk false positives). *)
  fun patVars at conSet whole acc =
    case patNode whole of
      PWild => acc
    | PVar v =>
        if elem (v, conSet) orelse elem (v, builtinCons) orelse startsUpperAlpha v
        then acc else (v, #var (at : locate) whole) :: acc
    | PLit _ => acc
    | PTuple ps => List.foldl (fn (p, a) => patVars at conSet p a) acc ps
    | PList ps => List.foldl (fn (p, a) => patVars at conSet p a) acc ps
    | PRecord (fs, _) =>
        List.foldl (fn ((_, p), a) => patVars at conSet p a) acc fs
    | PCon (_, p) => patVars at conSet p acc
    | PInfix (_, a, b) => patVars at conSet b (patVars at conSet a acc)
    | PTyped (p, _) => patVars at conSet p acc
    | PAs (v, p) =>
        let val acc' = patVars at conSet p acc
        in if elem (v, conSet) orelse startsUpperAlpha v then acc'
           else (v, #var at whole) :: acc'
        end

  (* ----------------------------------------------------------------- *)
  (* reference collection (all identifiers USED, over-approximating)   *)
  (* ----------------------------------------------------------------- *)

  fun refsTy (t, acc) =
    case t of
      TyVar _ => acc
    | TyCon (ts, id) => List.foldl refsTy (id :: acc) ts
    | TyTuple ts => List.foldl refsTy acc ts
    | TyArrow (a, b) => refsTy (b, refsTy (a, acc))
    | TyRecord fs => List.foldl (fn ((_, t), a) => refsTy (t, a)) acc fs

  fun refsPat (p, acc) =
    case patNode p of
      PWild => acc
    | PVar _ => acc
    | PLit _ => acc
    | PTuple ps => List.foldl refsPat acc ps
    | PList ps => List.foldl refsPat acc ps
    | PRecord (fs, _) => List.foldl (fn ((_, p), a) => refsPat (p, a)) acc fs
    | PCon (c, p) => refsPat (p, c :: acc)
    | PInfix (c, a, b) => refsPat (b, refsPat (a, c :: acc))
    | PTyped (p, t) => refsTy (t, refsPat (p, acc))
    | PAs (_, p) => refsPat (p, acc)

  fun refsExp (e, acc) =
    case expNode e of
      ELit _ => acc
    | EVar id => id :: acc
    | ESelector _ => acc
    | ETuple xs => List.foldl refsExp acc xs
    | EList xs => List.foldl refsExp acc xs
    | ERecord fs => List.foldl (fn ((_, e), a) => refsExp (e, a)) acc fs
    | ESeq xs => List.foldl refsExp acc xs
    | EApp (a, b) => refsExp (b, refsExp (a, acc))
    | EInfix (id, a, b) => refsExp (b, refsExp (a, id :: acc))
    | ETyped (a, t) => refsTy (t, refsExp (a, acc))
    | EAndalso (a, b) => refsExp (b, refsExp (a, acc))
    | EOrelse (a, b) => refsExp (b, refsExp (a, acc))
    | EHandle (a, ms) => refsArms (ms, refsExp (a, acc))
    | ERaise a => refsExp (a, acc)
    | EIf (a, b, c) => refsExp (c, refsExp (b, refsExp (a, acc)))
    | EWhile (a, b) => refsExp (b, refsExp (a, acc))
    | ECase (a, ms) => refsArms (ms, refsExp (a, acc))
    | EFn ms => refsArms (ms, acc)
    | ELet (ds, b) => refsExp (b, refsDecs (ds, acc))
  and refsArms (ms, acc) =
    List.foldl (fn ((p, e), a) => refsExp (e, refsPat (p, a))) acc ms
  and refsDec (d, acc) =
    case decNode d of
      DVal (_, binds, _) =>
        List.foldl (fn ((p, e), a) => refsExp (e, refsPat (p, a))) acc binds
    | DFun (_, funs) =>
        List.foldl
          (fn ((_, cls), a) =>
             List.foldl
               (fn ({pats, ret, body}, a2) =>
                  let
                    val a3 = List.foldl refsPat a2 pats
                    val a4 = case ret of SOME t => refsTy (t, a3) | NONE => a3
                  in refsExp (body, a4) end)
               a cls)
          acc funs
    | DType binds => List.foldl (fn ((_, _, t), a) => refsTy (t, a)) acc binds
    | DDatatype (dbs, withs) =>
        let
          val a1 =
            List.foldl
              (fn (db, a) =>
                 List.foldl
                   (fn ((_, SOME t), a2) => refsTy (t, a2) | ((_, NONE), a2) => a2)
                   a (#cons db))
              acc dbs
        in List.foldl (fn ((_, _, t), a) => refsTy (t, a)) a1 withs end
    | DException ebs =>
        List.foldl
          (fn ((_, SOME t), a) => refsTy (t, a) | ((_, NONE), a) => a) acc ebs
    | DOpen _ => acc
    | DLocal (d1, d2) => refsDecs (d2, refsDecs (d1, acc))
    | DInfix _ => acc
    | DInfixr _ => acc
    | DNonfix _ => acc
    | DStructure binds => List.foldl (fn ((_, se), a) => refsStr (se, a)) acc binds
    | DSignature _ => acc
    | DFunctor binds => List.foldl (fn (fb, a) => refsStr (#body fb, a)) acc binds
  and refsDecs (ds, acc) = List.foldl refsDec acc ds
  and refsStr (se, acc) =
    case se of
      StrStruct ds => refsDecs (ds, acc)
    | StrId _ => acc
    | StrApp (_, se') => refsStr (se', acc)
    | StrLet (ds, se') => refsStr (se', refsDecs (ds, acc))
    | StrConstraint (se', _, _) => refsStr (se', acc)

  (* ----------------------------------------------------------------- *)
  (* rule: unused bindings                                             *)
  (* ----------------------------------------------------------------- *)

  fun unusedAt at prog =
    let
      val (allDecs, _) = collectAll prog
      val { conSet } = datatypeInfo allDecs
      val out = ref ([] : diagnostic list)
      fun emit (sp, sev, msg) =
        out := { span = sp, severity = sev, rule = "unused",
                 message = msg, fix = NONE } :: !out
      fun flagVar sev kind (v, sp) =
        if startsUnderscore v then ()
        else emit (sp, sev, "unused " ^ kind ^ " `" ^ v ^ "`")

      fun vArm (p, e) =
        let
          val used = refsExp (e, [])
          val vars = patVars at conSet p []
        in
          List.app (fn (v, sp) =>
                      if elem (v, used) then () else flagVar Hint "variable" (v, sp))
                   vars;
          vExp e
        end
      and vExp e =
        case expNode e of
          ELit _ => ()
        | EVar _ => ()
        | ESelector _ => ()
        | ETuple xs => List.app vExp xs
        | EList xs => List.app vExp xs
        | ERecord fs => List.app (fn (_, e) => vExp e) fs
        | ESeq xs => List.app vExp xs
        | EApp (a, b) => (vExp a; vExp b)
        | EInfix (_, a, b) => (vExp a; vExp b)
        | ETyped (a, _) => vExp a
        | EAndalso (a, b) => (vExp a; vExp b)
        | EOrelse (a, b) => (vExp a; vExp b)
        | EHandle (a, ms) => (vExp a; List.app vArm ms)
        | ERaise a => vExp a
        | EIf (a, b, c) => (vExp a; vExp b; vExp c)
        | EWhile (a, b) => (vExp a; vExp b)
        | ECase (a, ms) => (vExp a; List.app vArm ms)
        | EFn ms => List.app vArm ms
        | ELet (ds, body) => vLet (ds, body)
      and vLet (ds, body) =
        let
          val used = refsDecs (ds, refsExp (body, []))
        in
          List.app (flagLetDec used) ds;
          List.app vDec ds;
          vExp body
        end
      and flagLetDec used d =
        case decNode d of
          DVal (_, binds, _) =>
            List.app
              (fn (p, _) =>
                 List.app
                   (fn (v, sp) =>
                      if elem (v, used) then ()
                      else flagVar Warning "value" (v, sp))
                   (patVars at conSet p []))
              binds
        | DFun (_, funs) =>
            List.app
              (fn (name, _) =>
                 if elem (name, conSet) orelse startsUpperAlpha name
                    orelse startsUnderscore name then ()
                 else if elem (name, used) then ()
                 else emit (decSpan d, Warning,
                            "unused function `" ^ name ^ "`"))
              funs
        | _ => ()
      and vDec d =
        case decNode d of
          DVal (_, binds, _) => List.app (fn (_, e) => vExp e) binds
        | DFun (_, funs) =>
            List.app
              (fn (_, cls) =>
                 List.app
                   (fn {pats, body, ...} =>
                      let
                        val used = refsExp (body, [])
                        val vars =
                          List.concat (List.map (fn p => patVars at conSet p []) pats)
                      in
                        List.app
                          (fn (v, sp) =>
                             if elem (v, used) then ()
                             else flagVar Hint "parameter" (v, sp))
                          vars;
                        vExp body
                      end)
                   cls)
              funs
        | DLocal (d1, d2) =>
            let
              val used = refsDecs (d2, refsDecs (d1, []))
            in
              List.app (flagLetDec used) d1;
              List.app vDec d1;
              List.app vDec d2
            end
        | DStructure binds => List.app (fn (_, se) => vStr se) binds
        | DFunctor binds => List.app (fn fb => vStr (#body fb)) binds
        | _ => ()
      and vStr se =
        case se of
          StrStruct ds => List.app vDec ds
        | StrLet (ds, se') => (List.app vDec ds; vStr se')
        | StrConstraint (se', _, _) => vStr se'
        | _ => ()
    in
      List.app vDec prog;
      List.rev (!out)
    end

  (* ----------------------------------------------------------------- *)
  (* rule: shadowing                                                   *)
  (* ----------------------------------------------------------------- *)

  fun shadowingAt at prog =
    let
      val (allDecs, _) = collectAll prog
      val { conSet } = datatypeInfo allDecs
      val out = ref ([] : diagnostic list)
      fun emit (sp, v) =
        out := { span = sp, severity = Warning, rule = "shadow",
                 message = "binding of `" ^ v ^ "` shadows an earlier binding",
                 fix = NONE } :: !out
      (* introduce names: flag those already in env, then extend env *)
      fun intro env vs =
        List.foldl
          (fn ((v, sp), e) => (if elem (v, e) then emit (sp, v) else (); v :: e))
          env vs
      fun extend env vs = List.foldl (fn ((v, _), e) => v :: e) env vs
      fun bindPat env p = intro env (patVars at conSet p [])

      fun sExp env e =
        case expNode e of
          ELit _ => ()
        | EVar _ => ()
        | ESelector _ => ()
        | ETuple xs => List.app (sExp env) xs
        | EList xs => List.app (sExp env) xs
        | ERecord fs => List.app (fn (_, e) => sExp env e) fs
        | ESeq xs => List.app (sExp env) xs
        | EApp (a, b) => (sExp env a; sExp env b)
        | EInfix (_, a, b) => (sExp env a; sExp env b)
        | ETyped (a, _) => sExp env a
        | EAndalso (a, b) => (sExp env a; sExp env b)
        | EOrelse (a, b) => (sExp env a; sExp env b)
        | EHandle (a, ms) => (sExp env a; List.app (sArm env) ms)
        | ERaise a => sExp env a
        | EIf (a, b, c) => (sExp env a; sExp env b; sExp env c)
        | EWhile (a, b) => (sExp env a; sExp env b)
        | ECase (a, ms) => (sExp env a; List.app (sArm env) ms)
        | EFn ms => List.app (sArm env) ms
        | ELet (ds, body) => let val env' = sDecs env ds in sExp env' body end
      and sArm env (p, e) = let val env' = bindPat env p in sExp env' e end
      and sDec env d =
        case decNode d of
          DVal (_, binds, _) =>
            (List.app (fn (_, e) => sExp env e) binds;
             intro env
               (List.concat
                  (List.map (fn (p, _) => patVars at conSet p []) binds)))
        | DFun (_, funs) =>
            let
              val names =
                List.mapPartial
                  (fn (nm, _) =>
                     if elem (nm, conSet) orelse startsUpperAlpha nm then NONE
                     else SOME (nm, decSpan d))
                  funs
              val env1 = intro env names
            in
              List.app
                (fn (_, cls) =>
                   List.app
                     (fn {pats, body, ...} =>
                        let val envB = List.foldl (fn (p, e) => bindPat e p) env1 pats
                        in sExp envB body end)
                     cls)
                funs;
              env1
            end
        | DLocal (d1, d2) =>
            let
              val env1 = sDecs env d1
              val _ = sDecs env1 d2
              val exports =
                List.concat (List.map (fn d => bound1 conSet d) d2)
            in extend env exports end
        | DStructure binds =>
            (List.app (fn (_, se) => sStr env se) binds; env)
        | DFunctor binds =>
            (List.app (fn fb => sStr env (#body fb)) binds; env)
        | _ => env
      and sDecs env ds = List.foldl (fn (d, e) => sDec e d) env ds
      and sStr env se =
        case se of
          StrStruct ds => ignore (sDecs env ds)
        | StrLet (ds, se') => let val e = sDecs env ds in sStr e se' end
        | StrConstraint (se', _, _) => sStr env se'
        | _ => ()
    in
      ignore (sDecs [] prog);
      List.rev (!out)
    end

  (* names bound by a single dec at its own level (value variables) *)
  and bound1 conSet d =
    case decNode d of
      DVal (_, binds, _) =>
        List.concat (List.map (fn (p, _) => patVars fromTree conSet p []) binds)
    | DFun (_, funs) =>
        List.mapPartial
          (fn (nm, _) =>
             if elem (nm, conSet) orelse startsUpperAlpha nm then NONE
             else SOME (nm, decSpan d))
          funs
    | DLocal (_, d2) => List.concat (List.map (fn d => bound1 conSet d) d2)
    | _ => []

  (* ----------------------------------------------------------------- *)
  (* rule: dead open                                                   *)
  (* ----------------------------------------------------------------- *)

  fun deadOpen prog =
    let
      val (allDecs, _) = collectAll prog
      val { conSet } = datatypeInfo allDecs
      val out = ref ([] : diagnostic list)
      fun emit (sp, m) =
        out := { span = sp, severity = Hint, rule = "dead-open",
                 message = "unused open of `" ^ m
                           ^ "` (no qualified or free reference to it)",
                 fix = NONE } :: !out

      (* What the code after an `open` uses that the `open` could have supplied.
         A name counts unless it is bound between the `open` and its use: an
         `open` rebinds earlier declarations and the basis alike. `heads`
         collects structure names (qualifiers included), `free` is set by any
         other name, or when the opened names become visible outside. *)
      val heads = ref ([] : string list)
      val free = ref false

      (* names bound since the `open`: values, types, structures *)
      type env = { v : string list, t : string list, s : string list }
      val emptyEnv : env = { v = [], t = [], s = [] }
      fun addV (vs, { v, t, s } : env) : env = { v = vs @ v, t = t, s = s }
      fun addT (ts, { v, t, s } : env) : env = { v = v, t = ts @ t, s = s }
      fun addS (ss, { v, t, s } : env) : env = { v = v, t = t, s = ss @ s }

      fun useStr (env : env) id =
        let val h = qualHead id
        in if elem (h, #s env) then () else heads := h :: !heads end
      fun useId (env : env) id =
        if isQualified id then useStr env id
        else if elem (id, #v env) orelse elem (id, fixedIds) then ()
        else free := true
      fun useTy (env : env) ty =
        List.app
          (fn id => if isQualified id then useStr env id
                    else if elem (id, #t env) then () else free := true)
          (refsTy (ty, []))
      fun useTyOpt env tyOpt =
        case tyOpt of SOME t => useTy env t | NONE => ()

      fun fePat env p =
        case patNode p of
          PWild => env
        | PVar v =>
            if elem (v, conSet) orelse startsUpperAlpha v orelse isQualified v
            then (useId env v; env)
            else addV ([v], env)
        | PLit _ => env
        | PTuple ps => List.foldl (fn (p, e) => fePat e p) env ps
        | PList ps => List.foldl (fn (p, e) => fePat e p) env ps
        | PRecord (fs, _) =>
            List.foldl (fn ((_, p), e) => fePat e p) env fs
        | PCon (c, p) => (useId env c; fePat env p)
        | PInfix (c, a, b) => (useId env c; fePat (fePat env a) b)
        | PTyped (p, t) => (useTy env t; fePat env p)
        | PAs (v, p) => addV ([v], fePat env p)

      fun feDatbinds env dbs =
        List.app
          (fn (db : datbind) => List.app (fn (_, t) => useTyOpt env t) (#cons db))
          dbs

      fun feSig env se =
        case se of
          SigSig sps => ignore (List.foldl (fn (sp, e) => feSpec e sp) env sps)
        | SigId _ => ()
        | SigWhere (se', ts) =>
            (feSig env se'; List.app (fn (_, _, t) => useTy env t) ts)
      and feSpec env sp =
        case specNode sp of
          SpecVal vs => (List.app (fn (_, t) => useTy env t) vs; env)
        | SpecType ts => addT (List.map #2 ts, env)
        | SpecEqtype ts => addT (List.map #2 ts, env)
        | SpecTypeDef ts =>
            (List.app (fn (_, _, t) => useTy env t) ts;
             addT (List.map #2 ts, env))
        | SpecDatatype dbs =>
            let val env' = addT (List.map #name dbs, env)
            in feDatbinds env' dbs; env' end
        | SpecException ebs => (List.app (fn (_, t) => useTyOpt env t) ebs; env)
        | SpecStructure ss =>
            (List.app (fn (_, se) => feSig env se) ss; addS (List.map #1 ss, env))
        | SpecInclude se => (feSig env se; env)

      fun feExp env e =
        case expNode e of
          ELit _ => ()
        | EVar id => useId env id
        | ESelector _ => ()
        | ETuple xs => List.app (feExp env) xs
        | EList xs => List.app (feExp env) xs
        | ERecord fs => List.app (fn (_, e) => feExp env e) fs
        | ESeq xs => List.app (feExp env) xs
        | EApp (a, b) => (feExp env a; feExp env b)
        | EInfix (id, a, b) => (useId env id; feExp env a; feExp env b)
        | ETyped (a, t) => (useTy env t; feExp env a)
        | EAndalso (a, b) => (feExp env a; feExp env b)
        | EOrelse (a, b) => (feExp env a; feExp env b)
        | EHandle (a, ms) => (feExp env a; List.app (feArm env) ms)
        | ERaise a => feExp env a
        | EIf (a, b, c) => (feExp env a; feExp env b; feExp env c)
        | EWhile (a, b) => (feExp env a; feExp env b)
        | ECase (a, ms) => (feExp env a; List.app (feArm env) ms)
        | EFn ms => List.app (feArm env) ms
        | ELet (ds, b) => feExp (feDecs env ds) b
      and feArm env (p, e) = feExp (fePat env p) e
      and feDec env d =
        case decNode d of
          DVal (_, binds, _) =>
            (List.app (fn (_, e) => feExp env e) binds;
             List.foldl (fn ((p, _), e) => fePat e p) env binds)
        | DFun (_, funs) =>
            let
              val env1 = addV (List.map #1 funs, env)
            in
              List.app
                (fn (_, cls) =>
                   List.app
                     (fn {pats, ret, body} =>
                        (useTyOpt env1 ret;
                         feExp (List.foldl (fn (p, e) => fePat e p) env1 pats) body))
                     cls)
                funs;
              env1
            end
        | DType binds =>
            (List.app (fn (_, _, t) => useTy env t) binds;
             addT (List.map #2 binds, env))
        | DDatatype (dbs, withs) =>
            let
              val env1 = addT (List.map #name dbs @ List.map #2 withs, env)
            in
              feDatbinds env1 dbs;
              List.app (fn (_, _, t) => useTy env1 t) withs;
              addV (List.concat (List.map (fn db => List.map #1 (#cons db)) dbs),
                    env1)
            end
        | DException ebs =>
            (List.app (fn (_, t) => useTyOpt env t) ebs;
             addV (List.map #1 ebs, env))
        | DOpen ms => (List.app (useStr env) ms; env)
        | DLocal (d1, d2) =>
            let
              val env1 = feDecs env d1
              val env2 = feDecs env1 d2
              (* only what d2 added is visible after the `end` *)
              fun added f =
                List.take (f env2, List.length (f env2) - List.length (f env1))
            in addV (added #v, addT (added #t, addS (added #s, env))) end
        | DInfix _ => env
        | DInfixr _ => env
        | DNonfix _ => env
        | DStructure binds =>
            (List.app (fn (_, se) => feStr env se) binds;
             addS (List.map #1 binds, env))
        | DSignature binds => (List.app (fn (_, se) => feSig env se) binds; env)
        | DFunctor binds =>
            (List.app
               (fn {arg, argSig, ascription, body, ...} =>
                  let val env1 = addS ([arg], env)
                  in
                    feSig env argSig;
                    case ascription of
                      SOME (_, se) => feSig env1 se
                    | NONE => ();
                    feStr env1 body
                  end)
               binds;
             env)
      and feDecs env ds = List.foldl (fn (d, e) => feDec e d) env ds
      and feStr env se =
        case se of
          StrStruct ds => ignore (feDecs env ds)
        | StrId id => useStr env id
        | StrApp (_, se') => feStr env se'
        | StrLet (ds, se') => feStr (feDecs env ds) se'
        | StrConstraint (se', sg, _) => (feStr env se'; feSig env sg)

      (* `rest` follows the open in its own declaration list; `cont` analyzes
         whatever else the opened names are visible in after that list. A name
         listed in the same `open` is a structure that exists outside it. *)
      fun checkOpen (sp, ms, rest, cont) =
        ( heads := []; free := false
        ; cont (feDecs emptyEnv rest)
        ; List.app
            (fn m =>
               if !free
                  orelse List.exists (fn h => h = qualHead m orelse not (elem (h, ms)))
                                     (!heads)
               then () else emit (sp, m))
            ms )

      (* walk the program to find every `open` *)
      fun walkDecs decs cont =
        case decs of
          [] => ()
        | d :: rest =>
            ( (case decNode d of
                 DOpen ms => checkOpen (decSpan d, ms, rest, cont)
               | _ => ())
            ; walkDec d (fn env => cont (feDecs env rest))
            ; walkDecs rest cont )
      and walkDec d cont =
        case decNode d of
          DVal (_, binds, _) => List.app (fn (_, e) => walkExp e) binds
        | DFun (_, funs) =>
            List.app (fn (_, cls) => List.app (fn {body, ...} => walkExp body) cls)
                     funs
        | DLocal (d1, d2) =>
            ( walkDecs d1 (fn env => ignore (feDecs env d2))
            ; walkDecs d2 cont )
        | DStructure binds => List.app (fn (_, se) => walkStr se) binds
        | DFunctor binds => List.app (fn fb => walkStr (#body fb)) binds
        | _ => ()
      and walkExp e =
        case expNode e of
          ELit _ => ()
        | EVar _ => ()
        | ESelector _ => ()
        | ETuple xs => List.app walkExp xs
        | EList xs => List.app walkExp xs
        | ERecord fs => List.app (fn (_, e) => walkExp e) fs
        | ESeq xs => List.app walkExp xs
        | EApp (a, b) => (walkExp a; walkExp b)
        | EInfix (_, a, b) => (walkExp a; walkExp b)
        | ETyped (a, _) => walkExp a
        | EAndalso (a, b) => (walkExp a; walkExp b)
        | EOrelse (a, b) => (walkExp a; walkExp b)
        | EHandle (a, ms) => (walkExp a; List.app walkArm ms)
        | ERaise a => walkExp a
        | EIf (a, b, c) => (walkExp a; walkExp b; walkExp c)
        | EWhile (a, b) => (walkExp a; walkExp b)
        | ECase (a, ms) => (walkExp a; List.app walkArm ms)
        | EFn ms => List.app walkArm ms
        | ELet (ds, body) => walkDecs ds (fn env => feExp env body)
      and walkArm (_, e) = walkExp e
      and walkStr se =
        case se of
          (* an open here re-exports its names as components of the structure *)
          StrStruct ds => walkDecs ds (fn _ => free := true)
        | StrLet (ds, se') => (walkDecs ds (fn env => feStr env se'); walkStr se')
        | StrConstraint (se', _, _) => walkStr se'
        | _ => ()
    in
      walkDecs prog (fn _ => ());
      List.rev (!out)
    end

  (* ----------------------------------------------------------------- *)
  (* rule: non-exhaustive match (datatypes declared in the same file)  *)
  (* ----------------------------------------------------------------- *)

  fun nonExhaustiveAt (at : locate) prog =
    let
      val (_, allExps) = collectAll prog
      val out = ref ([] : diagnostic list)
      (* CATCHALL = arm definitely matches anything; OTHER = pattern we don't
         analyze; CON c = a constructor head *)
      datatype head = CATCHALL | OTHER | CON of string
      fun headOf ownerOf p =
        case patNode p of
          PWild => CATCHALL
        | PVar v => (case ownerOf v of SOME _ => CON v | NONE => CATCHALL)
        | PCon (c, _) => CON c
        | PInfix (c, _, _) => CON c
        | PAs (_, p) => headOf ownerOf p
        | PTyped (p, _) => headOf ownerOf p
        | _ => OTHER

      (* datatypes: those in scope at the match, innermost first *)
      fun analyze (arms, sp, datatypes) =
        let
          fun ownerOf c = List.find (fn (_, cs) => elem (c, cs)) datatypes
          val heads = List.map (fn (p, _) => headOf ownerOf p) arms
        in
          if List.exists (fn CATCHALL => true | _ => false) heads then ()
          else if List.exists (fn OTHER => true | _ => false) heads then ()
          else
            let
              val cons = List.mapPartial (fn CON c => SOME c | _ => NONE) heads
            in
              case cons of
                [] => ()
              | c0 :: _ =>
                  (case ownerOf c0 of
                     NONE => ()
                   | SOME (t, full) =>
                       if List.all (fn c => ownerOf c = SOME (t, full)) cons then
                         let
                           val covered = dedup cons
                           val missing =
                             List.filter (fn c => not (elem (c, covered))) full
                         in
                           if null missing then ()
                           else
                             out :=
                               { span = sp, severity = Warning,
                                 rule = "nonexhaustive",
                                 message =
                                   "non-exhaustive match on datatype `" ^ t
                                   ^ "`: missing "
                                   ^ String.concatWith ", "
                                       (List.map (fn c => "`" ^ c ^ "`") missing),
                                 fix = NONE } :: !out
                         end
                       else ())
            end
        end
    in
      List.app
        (fn (e, datatypes) =>
           case expNode e of
             ECase (_, arms) => analyze (arms, #match at e, datatypes)
           | EFn arms => analyze (arms, #match at e, datatypes)
           | _ => ())
        allExps;
      List.rev (!out)
    end

  (* ----------------------------------------------------------------- *)
  (* rule: naming conventions                                          *)
  (* ----------------------------------------------------------------- *)

  fun namingAt (at : locate) prog =
    let
      val (allDecs, _) = collectAll prog
      val { conSet } = datatypeInfo allDecs
      val out = ref ([] : diagnostic list)
      fun emit (sp, msg) =
        out := { span = sp, severity = Hint, rule = "naming",
                 message = msg, fix = NONE } :: !out
      fun checkDec d =
        case decNode d of
          DVal (_, binds, _) =>
            List.app
              (fn (p, _) =>
                 case patNode p of
                   PVar v =>
                     if not (elem (v, conSet)) andalso startsUpperAlpha v
                     then emit (#var at p,
                                "value `" ^ v
                                ^ "` should start with a lower-case letter")
                     else ()
                 | _ => ())
              binds
        | DFun (_, funs) =>
            List.app
              (fn (name, _) =>
                 if not (elem (name, conSet)) andalso startsUpperAlpha name
                 then emit (decSpan d,
                            "function `" ^ name
                            ^ "` should start with a lower-case letter")
                 else ())
              funs
        | DDatatype (dbs, _) =>
            List.app
              (fn db =>
                 List.app
                   (fn (c, _) =>
                      if startsLowerAlpha c then
                        emit (decSpan d,
                              "constructor `" ^ c
                              ^ "` should start with an upper-case letter")
                      else ())
                   (#cons db))
              dbs
        | DException ebs =>
            List.app
              (fn (c, _) =>
                 if startsLowerAlpha c then
                   emit (decSpan d,
                         "exception `" ^ c
                         ^ "` should start with an upper-case letter")
                 else ())
              ebs
        | _ => ()
    in
      List.app checkDec allDecs;
      List.rev (!out)
    end

  (* ----------------------------------------------------------------- *)
  (* rule: redundant parentheses (token-level)                         *)
  (* ----------------------------------------------------------------- *)

  (* Run the frontend with every failure turned into `Parse`. *)
  fun frontend f src =
    f src
    handle Parser.Parse m => raise Parse m
         | Lexer.Lex m => raise Parse m
         | Overflow => raise Parse "number out of range"
         | Subscript => raise Parse "malformed input"
         | Size => raise Parse "malformed input"

  (* characters that would join an adjacent token *)
  fun isJoining c =
    Char.isAlphaNum c orelse Char.contains "_'!%&$#+-/:<=>?@\\~`^|*" c

  fun redundantParens src =
    let
      val toks = Vector.fromList (frontend Lexer.tokenize src)
      val n = Vector.length toks
      fun tk i = #1 (Vector.sub (toks, i))
      fun sp i = #2 (Vector.sub (toks, i))
      fun isLP i = (case tk i of Token.LPAREN => true | _ => false)
      fun isRP i = (case tk i of Token.RPAREN => true | _ => false)
      fun isAtom i =
        case tk i of
          Token.ID _ => true | Token.INT _ => true | Token.WORD _ => true
        | Token.REAL _ => true | Token.CHAR _ => true | Token.STRING _ => true
        | Token.TYVAR _ => true | _ => false

      (* source offset of a position, and the source text of token i *)
      val lineStarts =
        let
          fun go (i, acc) =
            if i >= String.size src then List.rev acc
            else go (i + 1, if String.sub (src, i) = #"\n" then i + 1 :: acc else acc)
        in Vector.fromList (go (0, [0])) end
      fun offset ({ line, col } : pos) = Vector.sub (lineStarts, line) + col
      fun textOf i =
        let val lo = offset (#lo (sp i))
        in String.substring (src, lo, offset (#hi (sp i)) - lo) end
      (* a string gap may hold line breaks; keep the message on one line *)
      fun oneLine s = String.map (fn c => if Char.isSpace c then #" " else c) s
      (* the replacement for `(` atom `)`, spaced from what surrounds it *)
      fun unwrapped i =
        let
          val lo = offset (#lo (sp (i - 1)))
          val hi = offset (#hi (sp (i + 1)))
          val before' = lo > 0 andalso isJoining (String.sub (src, lo - 1))
          val after' = hi < String.size src andalso isJoining (String.sub (src, hi))
        in (if before' then " " else "") ^ textOf i ^ (if after' then " " else "") end

      (* functorArg[i]: the `(` at i opens a functor argument, where it is
         required syntax. Found by tracking, per nesting level, whether we are
         in the header (before `=`) of a structure or functor binding, in the
         structure expression after it, or elsewhere. *)
      datatype mode = HEADER | STREXP | ELSEWHERE
      val functorArg = Array.array (n, false)
      fun markArgs (i, mode, stack) =
        if i >= n then ()
        else
          let
            fun prevIs f = i > 0 andalso f (tk (i - 1))
            fun next m = markArgs (i + 1, m, stack)
            fun push (saved, m) = markArgs (i + 1, m, saved :: stack)
            fun pop () =
              case stack of
                m :: rest => markArgs (i + 1, m, rest)
              | [] => markArgs (i + 1, ELSEWHERE, [])
          in
            case tk i of
              Token.LPAREN =>
                ( if mode = STREXP
                     andalso prevIs (fn Token.ID _ => true | _ => false)
                  then Array.update (functorArg, i, true) else ()
                ; push (mode, mode) )
            | Token.LBRACK => push (mode, ELSEWHERE)
            | Token.LBRACE => push (mode, ELSEWHERE)
            | Token.STRUCT => push (mode, ELSEWHERE)
            | Token.SIG => push (mode, ELSEWHERE)
            | Token.LET => push (mode, ELSEWHERE)
            | Token.LOCAL => push (ELSEWHERE, ELSEWHERE)
            | Token.IN =>
                next (case stack of STREXP :: _ => STREXP | _ => ELSEWHERE)
            | Token.RPAREN => pop ()
            | Token.RBRACK => pop ()
            | Token.RBRACE => pop ()
            | Token.END => pop ()
            | Token.STRUCTURE => next HEADER
            | Token.FUNCTOR => next HEADER
            | Token.EQUALS => next (if mode = HEADER then STREXP else mode)
            | Token.AND => next (if mode = STREXP then HEADER else mode)
            | Token.TYPE =>  (* `where type` belongs to the binding *)
                next (if prevIs (fn t => t = Token.WHERE) then mode else ELSEWHERE)
            | Token.VAL => next ELSEWHERE
            | Token.FUN => next ELSEWHERE
            | Token.DATATYPE => next ELSEWHERE
            | Token.EXCEPTION => next ELSEWHERE
            | Token.OPEN => next ELSEWHERE
            | Token.SIGNATURE => next ELSEWHERE
            | Token.INFIX => next ELSEWHERE
            | Token.INFIXR => next ELSEWHERE
            | Token.NONFIX => next ELSEWHERE
            | Token.SEMICOLON => next ELSEWHERE
            | _ => next mode
          end
      val () = markArgs (0, ELSEWHERE, [])

      (* matching of parentheses: match[i] = index of partner, or ~1 *)
      val match = Array.array (n, ~1)
      fun buildMatch (i, stack) =
        if i >= n then ()
        else
          (case tk i of
             Token.LPAREN => buildMatch (i + 1, i :: stack)
           | Token.RPAREN =>
               (case stack of
                  j :: rest =>
                    (Array.update (match, i, j);
                     Array.update (match, j, i);
                     buildMatch (i + 1, rest))
                | [] => buildMatch (i + 1, []))
           | _ => buildMatch (i + 1, stack))
      val () = buildMatch (0, [])

      val out = ref ([] : diagnostic list)
      fun emit (lo, hi, msg, fx) =
        out := { span = Pos.mkSpan (#lo (sp lo), #hi (sp hi)),
                 severity = Hint, rule = "redundant-parens",
                 message = msg, fix = fx } :: !out

      fun scan i =
        if i >= n then ()
        else
          let
            val m = Array.sub (match, i)
          in
            if isLP i andalso i + 2 < n andalso isAtom (i + 1)
               andalso isRP (i + 2) andalso m = i + 2 then
              (if Array.sub (functorArg, i) then ()
               else
                 emit (i, i + 2,
                       "redundant parentheses around `"
                       ^ oneLine (textOf (i + 1)) ^ "`",
                       SOME (unwrapped (i + 1))))
            else if isLP i andalso m >= 0 andalso i + 1 < m
                    andalso isLP (i + 1) andalso Array.sub (match, i + 1) = m - 1
            then
              emit (i, m, "redundant nested parentheses", NONE)
            else ();
            scan (i + 1)
          end
    in
      scan 0;
      List.rev (!out)
    end

  (* ----------------------------------------------------------------- *)
  (* assembly                                                          *)
  (* ----------------------------------------------------------------- *)

  fun programRules at prog =
    unusedAt at prog
    @ shadowingAt at prog
    @ deadOpen prog
    @ nonExhaustiveAt at prog
    @ namingAt at prog

  val unusedBindings = unusedAt fromTree
  val shadowing = shadowingAt fromTree
  val nonExhaustive = nonExhaustiveAt fromTree
  val naming = namingAt fromTree
  val lintProgram = programRules fromTree

  fun cmpPos ({line = l1, col = c1} : pos, {line = l2, col = c2} : pos) =
    case Int.compare (l1, l2) of EQUAL => Int.compare (c1, c2) | r => r
  fun cmpSpan ({lo = lo1, hi = hi1} : span, {lo = lo2, hi = hi2} : span) =
    case cmpPos (lo1, lo2) of EQUAL => cmpPos (hi1, hi2) | r => r
  fun sevRank Error = 0 | sevRank Warning = 1 | sevRank Hint = 2
  fun cmpDiag (d1 : diagnostic, d2 : diagnostic) =
    case cmpSpan (#span d1, #span d2) of
      EQUAL =>
        (case Int.compare (sevRank (#severity d1), sevRank (#severity d2)) of
           EQUAL =>
             (case String.compare (#rule d1, #rule d2) of
                EQUAL => String.compare (#message d1, #message d2)
              | r => r)
         | r => r)
    | r => r

  (* deterministic, stable merge sort *)
  fun sortDiags xs =
    let
      fun merge ([], ys) = ys
        | merge (xs, []) = xs
        | merge (x :: xs, y :: ys) =
            (case cmpDiag (x, y) of
               GREATER => y :: merge (x :: xs, ys)
             | _ => x :: merge (xs, y :: ys))
      fun split (x :: y :: zs) =
            let val (a, b) = split zs in (x :: a, y :: b) end
        | split zs = (zs, [])
      fun msort [] = []
        | msort [x] = [x]
        | msort xs = let val (a, b) = split xs in merge (msort a, msort b) end
    in msort xs end

  fun lint src =
    let
      val toks = frontend Lexer.tokenize src
      val prog = frontend Parser.parse toks
    in sortDiags (programRules (fromTokens toks) prog @ redundantParens src) end

  fun report src =
    let
      val ds = lint src
      val body =
        case ds of
          [] => "No issues found."
        | _ => String.concatWith "\n" (List.map diagToString ds)
      val nE = List.length (List.filter (fn d => #severity d = Error) ds)
      val nW = List.length (List.filter (fn d => #severity d = Warning) ds)
      val nH = List.length (List.filter (fn d => #severity d = Hint) ds)
      val summary =
        Int.toString (List.length ds) ^ " issue(s): "
        ^ Int.toString nE ^ " error(s), "
        ^ Int.toString nW ^ " warning(s), "
        ^ Int.toString nH ^ " hint(s)"
    in body ^ "\n\n" ^ summary ^ "\n" end
    handle Parse m => "parse error: " ^ m ^ "\n"
end

(* Tests for sml-lint: golden vectors over small SML source snippets, each
   crafted to trigger (or deliberately NOT trigger) one rule. Diagnostics are
   compared as their canonical `diagToString` rendering, which pins down rule,
   severity, message AND span. Reference values were computed by hand against
   the snippets and verified against both compilers. *)

structure Tests =
struct
  open Harness

  (* full pipeline: parse + all rules, sorted *)
  fun diags src = List.map Lint.diagToString (Lint.lint src)

  (* a single program-level rule, run on a freshly parsed program *)
  fun pdiags rule src = List.map Lint.diagToString (rule (Parser.parseString src))

  fun runAll () =
    let
      val () = section "meta"
      val () = checkStringList "rule ids"
        (["unused", "shadow", "dead-open", "nonexhaustive",
          "redundant-parens", "naming"], Lint.rules)
      val () = checkString "severity error"   ("error",   Lint.severityToString Lint.Error)
      val () = checkString "severity warning" ("warning", Lint.severityToString Lint.Warning)
      val () = checkString "severity hint"    ("hint",    Lint.severityToString Lint.Hint)

      (* ---------------- rule: unused ---------------- *)
      val () = section "unused: let value"
      val () = checkStringList "let-bound value never used"
        (["0:16-0:17 [warning] unused: unused value `x`"],
         diags "val r = let val x = 1 in 2 end")
      val () = checkStringList "let-bound value used -> clean"
        ([], diags "val r = let val x = 1 in x + 1 end")

      val () = section "unused: let function"
      val () = checkStringList "let-bound fun never used"
        (["0:12-0:23 [warning] unused: unused function `g`"],
         diags "val r = let fun g x = x in 2 end")

      val () = section "unused: local"
      val () = checkStringList "local private binding never used in body"
        (["0:10-0:16 [warning] unused: unused value `secret`"],
         diags "local val secret = 1 in val pub = 2 end")

      val () = section "unused: parameters"
      val () = checkStringList "unused fun parameter (hint)"
        (["0:6-0:7 [hint] unused: unused parameter `x`"],
         diags "fun f x = 1")
      val () = checkStringList "used parameters -> clean"
        ([], diags "fun f (x, y) = x + y")
      val () = checkStringList "unused case-arm variable (hint)"
        (["0:24-0:25 [hint] unused: unused variable `b`"],
         diags "fun f p = case p of (a, b) => a")

      val () = section "layered patterns: the span is that of the variable"
      val () = checkStringList "unused layered parameter"
        (["0:7-0:8 [hint] unused: unused parameter `x`"],
         diags "fun f (x as (a, b)) = a + b")
      val () = checkStringList "longer name, on its own line"
        (["1:2-1:7 [hint] unused: unused parameter `whole`"],
         diags "fun f (\n  whole as\n  (a, b)) = a + b")
      val () = checkStringList "nested layered patterns"
        (["0:7-0:8 [hint] unused: unused parameter `x`",
          "0:12-0:13 [hint] unused: unused parameter `y`"],
         diags "fun f (x as y as (a, b)) = a + b")
      val () = checkStringList "shadowing by a layered variable"
        (["1:7-1:8 [warning] shadow: binding of `x` shadows an earlier binding"],
         diags "val x = 1\nfun f (x as (a, b)) = (x, a, b)")

      val () = checkStringList "after op"
        (["0:10-0:11 [hint] unused: unused parameter `x`"],
         diags "fun f (op x as (a, b)) = a + b")

      val () = section "parentheses are not part of what is reported"
      val () = checkStringList "parameter, with spaces and a comment"
        (["0:9-0:10 [hint] unused: unused parameter `x`",
          "0:22-0:23 [hint] unused: unused parameter `y`"],
         List.filter (String.isSubstring "unused") (diags "fun f ( (x)) ((* c *) y ) = 1"))
      val () = checkStringList "layered, with spaces"
        (["0:9-0:10 [hint] unused: unused parameter `x`"],
         List.filter (String.isSubstring "unused")
           (diags "fun f ( (x as ((a, b)) ) ) = a + b"))
      val () = checkStringList "let-bound value"
        (["0:17-0:18 [warning] unused: unused value `x`"],
         List.filter (String.isSubstring "unused") (diags "val r = let val (x) = 1 in 2 end"))
      val () = checkStringList "name of a value"
        (["0:5-0:6 [hint] naming: value `X` should start with a lower-case letter"],
         List.filter (String.isSubstring "naming") (diags "val (X) = 1"))
      val () = checkStringList "case"
        (["1:12-1:30 [warning] nonexhaustive: non-exhaustive match on datatype `d`: missing `R`"],
         List.filter (String.isSubstring "nonexh") (diags "datatype d = L | R\nfun f x = ( case x of L => (1) )"))

      val () = section "unused: top-level not flagged (treated as exported)"
      val () = checkStringList "top-level val never flagged"
        ([], diags "val publicValue = 42")
      val () = checkStringList "wildcard suppresses unused"
        ([], diags "val r = let val _ = 1 in 2 end")

      (* ---------------- rule: shadow ---------------- *)
      val () = section "shadow"
      val () = checkStringList "inner binding shadows outer of same name"
        (["1:16-1:17 [warning] shadow: binding of `x` shadows an earlier binding"],
         diags "val x = 1\nval y = let val x = 2 in x + x end")
      val () = checkStringList "distinct scopes do not shadow"
        ([], diags "fun f x = x\nfun g x = x")
      val () = checkStringList "shadowing the basis is not reported"
        ([], diags "val r = let val map = 5 in map end")

      (* ---------------- rule: dead-open ---------------- *)
      val () = section "dead-open"
      val () = checkStringList "open never referenced"
        (["0:0-0:8 [hint] dead-open: unused open of `Foo` (no qualified or free reference to it)"],
         diags "open Foo\nval x = 3")
      val () = checkStringList "qualified use keeps open alive"
        ([], diags "open Foo\nval x = Foo.bar 1")
      val () = checkStringList "free bare identifier suppresses dead-open"
        ([], diags "open Foo\nval x = bar 1")
      val () = checkStringList "multi-open flags only the unused one"
        (["0:0-0:8 [hint] dead-open: unused open of `B` (no qualified or free reference to it)"],
         diags "open A B\nval z = A.x")


      val dead = "[hint] dead-open: unused open of `Foo` (no qualified or free reference to it)"
      fun opens name (expected, src) =
        checkStringList name (expected, pdiags Lint.deadOpen src)
      val () = section "dead-open: both halves of local and let are scanned"
      val () = opens "local: use in the body" ([], "local open Foo in val x = bar 1 end")
      val () = opens "local: no use" (["0:6-0:14 " ^ dead], "local open Foo in val x = 3 end")
      val () = opens "local: use after end is not a use"
        (["0:6-0:14 " ^ dead], "local open Foo in val x = 3 end\nval y = bar 1")
      val () = opens "open in the body is visible after end"
        ([], "local val a = 1 in open Foo end\nval y = bar 1")
      val () = opens "structure-level let: use in the body"
        ([], "structure S = let open Foo in struct val x = bar 1 end end")
      val () = opens "structure-level let: no use"
        (["0:18-0:26 " ^ dead], "structure S = let open Foo in struct val x = 3 end end")
      val () = opens "expression let: use in the body" ([], "val r = let open Foo in bar end")
      val () = opens "expression let: no use" (["0:12-0:20 " ^ dead], "val r = let open Foo in 3 end")

      val () = section "dead-open: an open may rebind any earlier name"
      val () = opens "basis function" ([], "open Foo\nfun f v = length v")
      val () = opens "basis operator" ([], "open Foo\nval x = 1 + 2")
      val () = opens "value bound before the open" ([], "val a = 1\nopen Foo\nval b = a")
      val () = opens "constructor declared before the open"
        ([], "datatype t = A | B\nopen Foo\nval b = A")
      val () = opens "names bound after the open are not uses"
        (["0:0-0:8 " ^ dead],
         "open Foo\ndatatype t = A | B\nexception E\nfun f x = x\nval y = f A\nval z = E")
      val () = opens "names no structure can rebind are not uses"
        (["0:0-0:8 " ^ dead], "open Foo\nval x = [1] = 1 :: nil\nval y = ref true")
      val () = opens "a local's private name is not bound after its end"
        ([], "open Foo\nlocal val a = 1 in val b = a end\nval c = a")

      val () = section "dead-open: types and structures"
      val () = opens "type in a pattern" ([], "open Foo\nfun f (x : point) = x")
      val () = opens "type in an expression" ([], "open Foo\nval x = (3 : point)")
      val () = opens "type of a function result" ([], "open Foo\nfun f x : point = x")
      val () = opens "type in a type declaration" ([], "open Foo\ntype t = point")
      val () = opens "type in a datatype" ([], "open Foo\ndatatype t = A of point")
      val () = opens "type in an exception" ([], "open Foo\nexception E of point")
      val () = opens "type in a signature"
        ([], "open Foo\nsignature S = sig val x : point end")
      val () = opens "types bound after the open"
        (["0:0-0:8 " ^ dead],
         "open Foo\ndatatype t = A of t\ntype u = t\nfun f (x : u) : t = x\n"
         ^ "signature S = sig type v val x : v end")
      val () = opens "qualifier may be a substructure" ([], "open Foo\nval x = Bar.baz 1")
      val () = opens "structure alias" ([], "open Foo\nstructure B = Bar")
      val () = opens "functor argument" ([], "open Foo\nstructure B = F (Bar)")
      val () = opens "later open"
        (["1:0-1:8 [hint] dead-open: unused open of `Bar` (no qualified or free reference to it)"],
         "open Foo\nopen Bar")
      val () = opens "structures bound after the open"
        (["0:0-0:8 " ^ dead],
         "open Foo\nstructure B = struct val x = 1 end\nval y = B.x\n"
         ^ "functor F (X : S) = struct val z = X.z end")

      val () = section "dead-open: structure bodies re-export"
      val () = opens "open in a struct body"
        ([], "structure S = struct open Foo val extra = 1 end")
      val () = opens "open in the visible half of a local in a struct body"
        ([], "structure S = struct local val a = 1 in open Foo end end")
      val () = opens "open in the private half of a local in a struct body"
        (["0:27-0:35 " ^ dead], "structure S = struct local open Foo in val a = 1 end end")

      (* ---------------- rule: nonexhaustive ---------------- *)
      val () = section "nonexhaustive"
      val () = checkStringList "case missing one constructor"
        (["1:10-1:41 [warning] nonexhaustive: non-exhaustive match on datatype `color`: missing `Blue`"],
         diags "datatype color = Red | Green | Blue\nfun f c = case c of Red => 1 | Green => 2")
      val () = checkStringList "case missing several constructors (declared order)"
        (["1:10-1:26 [warning] nonexhaustive: non-exhaustive match on datatype `c`: missing `B`, `C`, `D`"],
         diags "datatype c = A | B | C | D\nfun f x = case x of A => 1")
      val () = checkStringList "fn missing a constructor"
        (["1:9-1:18 [warning] nonexhaustive: non-exhaustive match on datatype `d`: missing `R`"],
         diags "datatype d = L | R\nval f = (fn L => 1)")
      val () = checkStringList "exhaustive case -> clean"
        ([], diags "datatype c = A | B\nfun f x = case x of A => 1 | B => 2")
      val () = checkStringList "wildcard catch-all -> clean"
        ([], diags "datatype c = A | B | C\nfun f x = case x of A => 1 | _ => 2")
      val () = checkStringList "unknown (out-of-file) datatype not analyzed"
        ([], diags "fun f x = case x of SOME y => y | NONE => 0")

      val () = section "nonexhaustive: constructor scope"
      fun matches name (expected, src) =
        checkStringList name (expected, pdiags Lint.nonExhaustive src)
      val tABC = "structure P = struct datatype t = A | B | C end\n"
      val () = matches "same constructors in an earlier structure"
        ([], tABC ^ "structure Q = struct datatype u = A | B\n"
             ^ "fun f x = case x of A => 1 | B => 2 end")
      val () = matches "larger datatype in the later structure"
        (["2:10-2:35 [warning] nonexhaustive: non-exhaustive match on datatype `u`: missing `C`"],
         "structure P = struct datatype t = A | B end\n"
         ^ "structure Q = struct datatype u = A | B | C\n"
         ^ "fun f x = case x of A => 1 | B => 2 end")
      val () = matches "datatype not in scope at the match"
        ([], tABC ^ "fun f x = case x of A => 1 | B => 2")
      val () = matches "private to a local"
        ([], "local datatype t = A | B | C in val a = 1 end\n"
             ^ "fun f x = case x of A => 1 | B => 2")
      val () = matches "private datatype used inside its local"
        (["1:13-1:29 [warning] nonexhaustive: non-exhaustive match on datatype `t`: missing `B`"],
         "local datatype t = A | B\nin fun f x = case x of A => 1 end")
      val () = matches "declared in an enclosing let"
        (["0:34-0:43 [warning] nonexhaustive: non-exhaustive match on datatype `t`: missing `B`"],
         "val r = let datatype t = A | B in fn A => 1 end")

      (* ---------------- rule: redundant-parens ---------------- *)
      val () = section "redundant-parens"
      val () = checkStringList "atom in parens"
        (["0:8-0:11 [hint] redundant-parens: redundant parentheses around `1`"],
         diags "val x = (1)")
      val () = checkStringList "doubled parens"
        (["0:8-0:17 [hint] redundant-parens: redundant nested parentheses"],
         diags "val y = ((1 + 2))")
      val () = checkStringList "necessary parens -> clean"
        ([], diags "val x = (1 + 2) * 3")
      val () = checkStringList "tuple parens are not redundant"
        ([], diags "val p = (1, 2)")

      val () = section "redundant-parens: functor application"
      fun parens src = List.map Lint.diagToString (Lint.redundantParens src)
      fun required name src = checkStringList name ([], parens src)
      val () = required "functor argument" "structure A = F (S)"
      val () = required "after an ascription" "structure A :> SIG where type t = int = F (S)"
      val () = required "second binding" "structure A = F (S) and B : SIG = G (T)"
      val () = required "nested application" "structure A = F (G (S))"
      val () = required "functor body" "functor H (X : SIG) = F (X)"
      val () = required "body of a structure-level let" "structure A = let val x = 1 in F (S) end"
      val () = checkStringList "values inside a structure are still checked"
        (["0:30-0:33 [hint] redundant-parens: redundant parentheses around `x`"],
         parens "structure A = struct val y = f(x) end")
      val () = checkStringList "values after a structure are still checked"
        (["1:9-1:12 [hint] redundant-parens: redundant parentheses around `x`"],
         parens "structure A = F (S)\nval y = f(x)")
      val () = checkStringList "values in a functor argument are still checked"
        (["0:27-0:30 [hint] redundant-parens: redundant parentheses around `x`"],
         parens "structure A = F (val y = g (x))")

      val () = section "redundant-parens: message and fix quote the source"
      fun fixes src =
        List.map (fn d => Option.getOpt (#fix d, "NONE")) (Lint.redundantParens src)
      val () = checkStringList "escaped quote in fix" (["\"a\\\"b\""], fixes "val s = (\"a\\\"b\")")
      val () = checkStringList "escaped line feed stays escaped"
        (["0:8-0:16 [hint] redundant-parens: redundant parentheses around `\"x\\ny\"`"],
         parens "val s = (\"x\\ny\")")
      val () = checkStringList "string gap does not split the message"
        (["0:8-1:4 [hint] redundant-parens: redundant parentheses around `\"x\\ \\y\"`"],
         parens "val s = (\"x\\\n\\y\")")
      val () = checkStringList "char literal" (["#\"\\n\""], fixes "val c = (#\"\\n\")")
      val () = checkStringList "space where the atom would join its neighbours"
        ([" x", " y "], fixes "val y = f(x)\nval z = 1+(y)div 2")
      val () = checkStringList "no space where none is needed"
        (["x", "x"], fixes "val y = f (x)\nval z = [(x)]")

      (* ---------------- rule: naming ---------------- *)
      val () = section "naming"
      val () = checkStringList "capitalised function name"
        (["0:0-0:17 [hint] naming: function `Foo` should start with a lower-case letter"],
         diags "fun Foo x = x + 1")
      val () = checkStringList "capitalised value name"
        (["0:4-0:9 [hint] naming: value `Thing` should start with a lower-case letter"],
         diags "val Thing = 1")
      val () = checkStringList "lower-case constructor name"
        (["0:0-0:23 [hint] naming: constructor `bad` should start with an upper-case letter"],
         diags "datatype t = bad | Good")
      val () = checkStringList "lower-case exception name"
        (["0:0-0:14 [hint] naming: exception `oops` should start with an upper-case letter"],
         diags "exception oops")
      val () = checkStringList "conventional names -> clean"
        ([], diags "fun add x y = x + y\ndatatype rgb = Red | Green")

      (* ---------------- determinism / sorting / report ---------------- *)
      val () = section "ordering and report"
      val () = checkStringList "diagnostics sorted by span then severity then rule"
        (["0:0-0:8 [hint] dead-open: unused open of `Sys` (no qualified or free reference to it)",
          "1:0-1:41 [hint] naming: function `Go` should start with a lower-case letter",
          "1:19-1:26 [warning] unused: unused value `unusedv`",
          "1:29-1:32 [hint] redundant-parens: redundant parentheses around `n`"],
         diags "open Sys\nfun Go n = let val unusedv = (n) in 1 end")
      val () = check "lint is deterministic across runs"
        (diags "open Sys\nfun Go n = let val unusedv = (n) in 1 end"
         = diags "open Sys\nfun Go n = let val unusedv = (n) in 1 end")
      val () = checkString "report for a single hint"
        ("0:8-0:11 [hint] redundant-parens: redundant parentheses around `1`\n\n"
         ^ "1 issue(s): 0 error(s), 0 warning(s), 1 hint(s)\n",
         Lint.report "val x = (1)")
      val () = checkString "report for clean source"
        ("No issues found.\n\n0 issue(s): 0 error(s), 0 warning(s), 0 hint(s)\n",
         Lint.report "fun add x y = x + y")

      (* ---------------- per-rule entry points ---------------- *)
      val () = section "per-rule entry points"
      val () = checkStringList "unusedBindings"
        (["0:16-0:17 [warning] unused: unused value `x`"],
         pdiags Lint.unusedBindings "val r = let val x = 1 in 2 end")
      val () = checkStringList "shadowing"
        (["1:16-1:17 [warning] shadow: binding of `x` shadows an earlier binding"],
         pdiags Lint.shadowing "val x = 1\nval y = let val x = 2 in x + x end")
      val () = checkStringList "unusedBindings: parenthesised variables"
        (["0:7-0:8 [hint] unused: unused parameter `x`",
          "0:21-0:22 [hint] unused: unused parameter `y`",
          "0:26-0:28 [hint] unused: unused parameter `zz`"],
         pdiags Lint.unusedBindings "fun f (x as (a, b)) (y) ((zz as [])) = (a, b)")
      val () = checkStringList "nonExhaustive: parenthesised fn"
        (["1:10-1:19 [warning] nonexhaustive: non-exhaustive match on datatype `d`: missing `R`"],
         pdiags Lint.nonExhaustive "datatype d = L | R\nval f = ((fn L => 1))")
      val () = checkStringList "deadOpen"
        (["0:0-0:8 [hint] dead-open: unused open of `Foo` (no qualified or free reference to it)"],
         pdiags Lint.deadOpen "open Foo\nval x = 3")
      val () = checkStringList "nonExhaustive"
        (["1:10-1:41 [warning] nonexhaustive: non-exhaustive match on datatype `color`: missing `Blue`"],
         pdiags Lint.nonExhaustive
           "datatype color = Red | Green | Blue\nfun f c = case c of Red => 1 | Green => 2")
      val () = checkStringList "naming"
        (["0:0-0:17 [hint] naming: function `Foo` should start with a lower-case letter"],
         pdiags Lint.naming "fun Foo x = x + 1")
      val () = checkStringList "redundantParens (source-level)"
        (["0:8-0:11 [hint] redundant-parens: redundant parentheses around `1`"],
         List.map Lint.diagToString (Lint.redundantParens "val x = (1)"))

      (* ---------------- parse failures surfaced as Parse ---------------- *)
      val () = section "parse failures"
      val () = check "genuine parse error raises Lint.Parse"
        ((let val _ = Lint.lint "val 1 = = =" in false end)
         handle Lint.Parse _ => true | _ => false)
      val () = check "report swallows parse errors cleanly"
        (String.isPrefix "parse error:" (Lint.report "val 1 = = ="))
      fun raisesParse f src =
        (ignore (f src); false) handle Lint.Parse _ => true | _ => false
      val badEscapes = ["val s = \"\\999\"", "val s = \"\\^1\"", "val c = #\"\\256\""]
      val () = check "out-of-range escape: lint raises Parse"
        (List.all (raisesParse Lint.lint) badEscapes)
      val () = check "out-of-range escape: redundantParens raises Parse"
        (List.all (raisesParse Lint.redundantParens) badEscapes)
      val () = check "out-of-range escape: report does not raise"
        (List.all (fn s => String.isPrefix "parse error:" (Lint.report s)
                           handle _ => false) badEscapes)
      val () = checkStringList "largest escape is accepted" ([], diags "val s = \"\\255\"")
    in
      Harness.run ()
    end

  val run = runAll
end

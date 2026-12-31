(* ppast.sig

   Deterministic pretty-printer from Ast back to SML source text. Layout is
   fixed (2-space block indentation, declarations one per line).

   The Ast holds no grouping parentheses and no `op`. The printer writes the
   parentheses that the tree needs, so that parse (pp t) = t, and no others. It
   is a fixed point after the first pass. Pure and deterministic.

   A tree alone does not tell everything about the text it was parsed from.
   `hints` reads the rest from that text:
     - parentheses that the tree does not need are kept around an operand of an
       infix operator, `andalso` or `orelse` if it is itself such an expression
       or an application to two or more arguments, around such an expression
       before `handle` or `: ty`, around a `case`, `fn` or `handle` that ends a
       match or a `fun`, around an infix pattern that is an operand, around a
       pattern after `as`, and around `e : ty` and `p : ty` anywhere;
     - a name keeps its `op`;
     - a record pattern keeps its short fields: `{a, b}` is not written out
       as `{a = a, b = b}`.
   Both matter if the text uses an infix operator declared in another file: the
   parser then reads `(a ++ b) + c` as an application, and only the parentheses
   of the source keep the meaning. Without hints, `op` goes before every name
   that is infix or symbolic. *)

signature PPAST =
sig
  val ppTy      : Ast.ty -> string
  val ppPat     : Ast.pat -> string
  val ppExp     : Ast.exp -> string
  val ppDec     : Ast.dec -> string
  val ppProgram : Ast.program -> string

  (* `parens sp`: the node with span `sp` stood in parentheses.
     `hasOp (name, sp)`: the name that starts the node with span `sp` had `op`.
     `opIn (name, sp)`: `op name` stood somewhere in the declaration with span
     `sp`; this is asked for the names that a `fun`, `datatype` or `exception`
     binds, which have no span of their own.
     `pun sp`: the variable with span `sp` is a record label that stood alone. *)
  type hints = { parens : Ast.span -> bool, hasOp : Ast.ident * Ast.span -> bool,
                 opIn : Ast.ident * Ast.span -> bool, pun : Ast.span -> bool }
  val noHints : hints
  (* for the trees parsed from this text; raises Lexer.Lex *)
  val hints : string -> hints

  (* The tree with its parentheses and `op`s made explicit, for a tool that
     lays the tokens out itself: `ESeq [e]` stands for `(e)`, `PTuple [p]` for
     `(p)`, a name that is written with `op` begins with "op ", and a record
     field whose pattern is `PVar ""` is the label alone. An `ESeq`
     of two or more expressions that is the body of a `let` stands for
     `e1; e2` without parentheses. *)
  val mark     : hints -> Ast.program -> Ast.program
  (* the text of a marked tree; ppProgram = ppMarked o mark noHints *)
  val ppMarked : Ast.program -> string
end

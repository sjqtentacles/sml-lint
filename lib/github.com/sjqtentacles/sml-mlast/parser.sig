(* parser.sig

   Recursive-descent parser for the SML'97 (Core + Modules) subset modelled by
   Ast. Infix expressions/patterns are resolved with a fixity environment that
   starts at the Basis defaults and is updated by infix/infixr/nonfix
   declarations as they are encountered (so user fixity affects parsing). A
   directive inside let, local or struct ends with that phrase, except that one
   in the second part of a local stays in force after it.

   Grouping parentheses are not retained in the tree. The parser threads the
   source spans carried by the lexer's positioned tokens into the AST nodes it
   builds (exp/pat/dec/spec). Raises Parse on a syntax error. Pure and
   deterministic. *)

signature PARSER =
sig
  exception Parse of string
  (* consumes the lexer's positioned token stream (v2, breaking) *)
  val parse       : Lexer.ptoken list -> Ast.program
  val parseString : string -> Ast.program
  val parseExp    : string -> Ast.exp

  (* `parseString` with the failure as a value: the message Parse (or, when
     `lexical`, Lexer.Lex) would carry and the source span at fault. For a
     syntax error that is normally the token that could not be accepted, an
     empty span at the end of the source when the input stops too early. *)
  type error = { message : string, span : Pos.span, lexical : bool }
  datatype 'a result = Ok of 'a | Error of error
  val parseStringResult : string -> Ast.program result
end

(* Lecture d'un fichier : le lexique (lexer.ml), puis la grammaire menhir
   (parser.mly), alimentée jeton par jeton avec les positions. *)

open Ast

let pos_of (l : Loc.t) : Lexing.position =
  { Lexing.pos_fname = l.file; pos_lnum = l.line; pos_bol = 0; pos_cnum = l.col - 1 }

let parse_file (path : string) (text : string) : file =
  let toks = Lexer.tokenize path text in
  let i = ref 0 in
  let lexbuf = Lexing.from_string "" in
  let next _ =
    let t = toks.(min !i (Array.length toks - 1)) in
    incr i;
    lexbuf.Lexing.lex_start_p <- pos_of t.Lexer.loc;
    lexbuf.Lexing.lex_curr_p <- pos_of t.Lexer.loc;
    t.Lexer.tok in
  match Parser.file next lexbuf with
  | (kind, fname, on_, from_, parents, decls) -> { path; kind; fname; on_; from_; parents; decls }
  | exception Parser.Error ->
      let t = toks.(max 0 (!i - 1)) in
      Loc.error t.Lexer.loc "erreur de syntaxe : « %s » inattendu" (Lexer.show t.Lexer.tok)

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic; s

let parse_path path = parse_file path (read_file path)

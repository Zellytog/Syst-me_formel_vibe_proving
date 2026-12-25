(* Analyse lexicale, écrite à la main (commentaires imbriqués, identificateurs
   UTF-8). Une parenthèse collée à un nom ou à « } » est LPAREN_ARGS :
   « c(x) » applique le symbole c, « f (x) » est une application de la
   langue objet. *)

open Parser

type tok = { tok : token; loc : Loc.t }

let keywords = [
  "sig", SIG; "theory", THEORY; "formal", FORMAL; "extends", EXTENDS; "on", ON;
  "uses", USES; "translate", TRANSLATE; "from", FROM; "to", TO; "transports", TRANSPORTS; "sort", SORT; "symbol", SYMBOL; "conv", CONV; "where", WHERE;
  "order", ORDER; "logic", LOGIC; "def", DEF; "axiom", AXIOM; "rule", RULE;
  "theorem", THEOREM; "proof", PROOF; "qed", QED; "forall", FORALL;
  "exists", EXISTS; "fun", FUN; "by", BY; "True", TRUE; "False", FALSE ]

let show = function
  | IDENT s -> s
  | INT n -> string_of_int n
  | LPAREN | LPAREN_ARGS -> "(" | RPAREN -> ")" | LBRACK -> "[" | RBRACK -> "]"
  | LBRACE -> "{" | RBRACE -> "}" | COMMA -> "," | DOT -> "." | COLON -> ":"
  | SEMI -> ";" | ARROW -> "->" | IFF -> "<->" | AND -> "/\\" | OR -> "\\/"
  | NOT -> "~" | EQ -> "=" | TURNSTILE -> "|-" | LONGARROW -> "==>"
  | LEADSTO -> "~>" | DEFEQ -> ":=" | BACKSLASH -> "\\" | UNDERSCORE -> "_"
  | EOF -> "fin de fichier"
  | t -> (match List.find_opt (fun (_, t') -> t' = t) keywords with
      | Some (k, _) -> k | None -> "?")

let is_ident_start c =
  (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || Char.code c >= 128

let is_ident_char c =
  is_ident_start c || (c >= '0' && c <= '9') || c = '_' || c = '\''

let tokenize (file : string) (s : string) : tok array =
  let n = String.length s in
  let toks = ref [] in
  let line = ref 1 and bol = ref 0 in
  let i = ref 0 in
  let adj = ref false in
  let loc_at j = { Loc.file; line = !line; col = j - !bol + 1 } in
  let push t j =
    (* une parenthèse collée à un nom ou à « } » ouvre des arguments *)
    let t = match t, !toks with
      | LPAREN, { tok = (IDENT _ | RBRACE); _ } :: _ when !adj -> LPAREN_ARGS
      | _ -> t in
    toks := { tok = t; loc = loc_at j } :: !toks; adj := true in
  let newline j = incr line; bol := j + 1 in
  while !i < n do
    let c = s.[!i] in
    let start = !i in
    let peek k = if !i + k < n then s.[!i + k] else '\000' in
    if c = '\n' then (newline !i; incr i; adj := false)
    else if c = ' ' || c = '\t' || c = '\r' then (incr i; adj := false)
    else if c = '(' && peek 1 = '*' then begin
      (* commentaire, imbriqué *)
      let depth = ref 1 in
      let l0 = loc_at start in
      i := !i + 2;
      while !depth > 0 do
        if !i >= n then Loc.error l0 "commentaire non terminé";
        if s.[!i] = '(' && !i + 1 < n && s.[!i + 1] = '*' then (incr depth; i := !i + 2)
        else if s.[!i] = '*' && !i + 1 < n && s.[!i + 1] = ')' then (decr depth; i := !i + 2)
        else begin if s.[!i] = '\n' then newline !i; incr i end
      done;
      adj := false
    end
    else if is_ident_start c then begin
      while !i < n && is_ident_char s.[!i] do incr i done;
      let w = String.sub s start (!i - start) in
      push (match List.assoc_opt w keywords with Some k -> k | None -> IDENT w) start
    end
    else if c >= '0' && c <= '9' then begin
      while !i < n && s.[!i] >= '0' && s.[!i] <= '9' do incr i done;
      push (INT (int_of_string (String.sub s start (!i - start)))) start
    end
    else begin
      let tok, len =
        match c, peek 1, peek 2 with
        | '<', '-', '>' -> IFF, 3
        | '=', '=', '>' -> LONGARROW, 3
        | '-', '>', _ -> ARROW, 2
        | '/', '\\', _ -> AND, 2
        | '\\', '/', _ -> OR, 2
        | '|', '-', _ -> TURNSTILE, 2
        | '~', '>', _ -> LEADSTO, 2
        | ':', '=', _ -> DEFEQ, 2
        | '(', _, _ -> LPAREN, 1
        | ')', _, _ -> RPAREN, 1
        | '[', _, _ -> LBRACK, 1
        | ']', _, _ -> RBRACK, 1
        | '{', _, _ -> LBRACE, 1
        | '}', _, _ -> RBRACE, 1
        | ',', _, _ -> COMMA, 1
        | '.', _, _ -> DOT, 1
        | ':', _, _ -> COLON, 1
        | ';', _, _ -> SEMI, 1
        | '~', _, _ -> NOT, 1
        | '=', _, _ -> EQ, 1
        | '\\', _, _ -> BACKSLASH, 1
        | '_', _, _ when not (is_ident_char (peek 1)) -> UNDERSCORE, 1
        | _ -> Loc.error (loc_at start) "caractère inattendu « %c »" c
      in
      i := !i + len;
      push tok start
    end
  done;
  toks := { tok = EOF; loc = loc_at n } :: !toks;
  Array.of_list (List.rev !toks)

(* Analyse syntaxique par descente récursive (grammaire :
   assistant/doc/grammaire.md). *)

open Lexer
open Ast

type st = { toks : tok array; mutable pos : int }

let keywords = [
  "sig"; "theory"; "formal"; "extends"; "on"; "uses"; "sort"; "symbol";
  "conv"; "where"; "order"; "logic"; "def"; "axiom"; "rule"; "theorem";
  "proof"; "qed"; "forall"; "exists"; "fun"; "by"; "True"; "False" ]

let is_kw s = List.mem s keywords

let peek st = st.toks.(st.pos)
let peek_at st k = st.toks.(min (st.pos + k) (Array.length st.toks - 1))
let advance st = st.pos <- st.pos + 1
let loc st = (peek st).loc

let fail st fmt =
  Printf.ksprintf (fun s -> raise (Loc.Error (loc st, s))) fmt

let expect st t =
  if (peek st).tok = t then advance st
  else fail st "« %s » attendu, « %s » trouvé" (show t) (show (peek st).tok)

let is_tok st t = (peek st).tok = t
let accept st t = if is_tok st t then (advance st; true) else false

let is_kw_tok st s = match (peek st).tok with IDENT x -> x = s | _ -> false
let accept_kw st s = if is_kw_tok st s then (advance st; true) else false
let expect_kw st s =
  if not (accept_kw st s) then fail st "« %s » attendu, « %s » trouvé" s (show (peek st).tok)

(* Un identificateur qui n'est pas un mot-clé. *)
let ident st : name =
  match (peek st).tok with
  | IDENT s when not (is_kw s) -> let l = loc st in advance st; (l, s)
  | t -> fail st "identificateur attendu, « %s » trouvé" (show t)

let is_ident st = match (peek st).tok with IDENT s -> not (is_kw s) | _ -> false

(* séparés par des virgules *)
let comma_list st f =
  let x = f st in
  let rec go acc = if accept st COMMA then go (f st :: acc) else List.rev acc in
  go [x]

(* ---------- Sortes et spécifications ---------- *)

let rec ty st : ty =
  let a = ty_atom st in
  if is_tok st ARROW then begin
    advance st;
    let b = ty st in
    { tyloc = a.tyloc; ty = TyArr (a, b) }
  end else a

and ty_atom st =
  match (peek st).tok with
  | LPAREN -> advance st; let t = ty st in expect st RPAREN; t
  | IDENT s when not (is_kw s) -> let l = loc st in advance st; { tyloc = l; ty = TyName s }
  | t -> fail st "sorte attendue, « %s » trouvé" (show t)

let rec spec st : spec =
  let l = loc st in
  if is_tok st LBRACK then begin
    advance st;
    let args = if is_tok st RBRACK then [] else comma_list st spec in
    expect st RBRACK;
    expect st ARROW;
    let r = ty st in
    { sloc = l; sargs = args; sres = r }
  end else { sloc = l; sargs = []; sres = ty st }

(* {s, t} ou {s t} *)
let params st : name list =
  if accept st LBRACE then begin
    let rec go acc =
      if accept st RBRACE then List.rev acc
      else (ignore (accept st COMMA); go (ident st :: acc))
    in go []
  end else []

(* (x y : spec) (z : spec) … *)
let binders st : binder list =
  let rec go acc =
    if is_tok st LPAREN && (match (peek_at st 1).tok with IDENT _ -> true | _ -> false) then begin
      advance st;
      let rec names acc = if is_tok st COLON then List.rev acc else names (ident st :: acc) in
      let ns = names [] in
      if ns = [] then fail st "nom attendu";
      expect st COLON;
      let sp = spec st in
      expect st RPAREN;
      go (List.rev_append (List.map (fun n -> (n, sp)) ns) acc)
    end else List.rev acc
  in go []

(* x y : τ, z : τ' *)
let typed_names st : (name * ty) list =
  let group st =
    let rec names acc = if is_tok st COLON then List.rev acc else names (ident st :: acc) in
    let ns = names [] in
    expect st COLON;
    let t = ty st in
    List.map (fun n -> (n, t)) ns
  in
  List.concat (comma_list st group)

let guards st : guard list =
  if accept_kw st "where" then
    comma_list st (fun st ->
        let (l, g) = ident st in
        match g with
        | "data" -> GData (ty_atom st)
        | "quant" -> GQuant (ty_atom st)
        | _ -> raise (Loc.Error (l, "garde inconnue « " ^ g ^ " » (data ou quant)")))
  else []

(* ---------- Termes ---------- *)

let mk l t = { loc = l; t }

(* Le jeton courant commence-t-il un atome ? *)
let starts_atom st =
  match (peek st).tok with
  | IDENT ("True" | "False") -> true
  | IDENT s -> not (is_kw s)
  | LPAREN -> true
  | _ -> false

(* Des lieurs « x y . » en tête d'un argument ? *)
let binders_ahead st =
  let rec go k =
    match (peek_at st k).tok with
    | IDENT s when not (is_kw s) -> go (k + 1)
    | DOT -> k > 0
    | _ -> false
  in go 0

let rec term st : term =
  match (peek st).tok with
  | IDENT ("forall" | "exists" | "fun") -> quant st
  | _ -> iff st

and quant st =
  let l = loc st in
  match (peek st).tok with
  | IDENT "fun" ->
      advance st;
      let x = ident st in
      expect st COLON;
      let a = ty st in
      expect st DOT;
      mk l (Fun (x, a, term st))
  | IDENT (("forall" | "exists") as q) ->
      advance st;
      let rec names acc = if is_tok st COLON then List.rev acc else names (ident st :: acc) in
      let ns = names [] in
      if ns = [] then fail st "variable attendue";
      expect st COLON;
      let a = ty st in
      expect st COMMA;
      let body = term st in
      List.fold_right
        (fun x b -> mk l (if q = "forall" then All (x, a, b) else Ex (x, a, b)))
        ns body
  | _ -> assert false

and iff st =
  let a = imp st in
  if is_tok st IFF then begin
    let l = loc st in advance st;
    let b = imp_or_quant st in
    mk l (Iff (a, b))
  end else a

and imp_or_quant st =
  match (peek st).tok with
  | IDENT ("forall" | "exists" | "fun") -> quant st
  | _ -> imp st

and imp st =
  let a = disj st in
  if is_tok st ARROW then begin
    advance st;
    let b = imp_or_quant st in
    mk a.loc (Imp (a, b))
  end else a

and disj st =
  let a = conj st in
  if is_tok st OR then (advance st; let b = disj_rhs st in mk a.loc (Or (a, b))) else a

and disj_rhs st =
  match (peek st).tok with IDENT ("forall" | "exists" | "fun") -> quant st | _ -> disj st

and conj st =
  let a = neg st in
  if is_tok st AND then (advance st; let b = conj_rhs st in mk a.loc (And (a, b))) else a

and conj_rhs st =
  match (peek st).tok with IDENT ("forall" | "exists" | "fun") -> quant st | _ -> conj st

and neg st =
  if is_tok st NOT then begin
    let l = loc st in advance st;
    let a = match (peek st).tok with
      | IDENT ("forall" | "exists" | "fun") -> quant st
      | _ -> neg st in
    mk l (Not a)
  end else eq st

and eq st =
  let a = app st in
  if is_tok st EQ then (advance st; let b = app st in mk a.loc (Eq (a, b))) else a

and app st =
  let f = atom st in
  let rec go f = if starts_atom st then go (mk f.loc (App (f, atom st))) else f in
  go f

and atom st =
  let l = loc st in
  match (peek st).tok with
  | LPAREN -> advance st; let t = term st in expect st RPAREN; t
  | IDENT "True" -> advance st; mk l Top
  | IDENT "False" -> advance st; mk l Bot
  | IDENT s when not (is_kw s) ->
      advance st;
      let tys =
        if is_tok st LBRACE then begin
          advance st;
          let ts = if is_tok st RBRACE then [] else comma_list st ty in
          expect st RBRACE; Some ts
        end else None in
      let args =
        if is_tok st LPAREN && (peek st).adj then begin
          advance st;
          let a = if is_tok st RPAREN then [] else comma_list st arg in
          expect st RPAREN; Some a
        end else None in
      mk l (Var (s, tys, args))
  | t -> fail st "terme attendu, « %s » trouvé" (show t)

and arg st : arg =
  if binders_ahead st then begin
    let rec names acc = if accept st DOT then List.rev acc else names (ident st :: acc) in
    let bs = names [] in
    { binders = bs; body = term st }
  end else { binders = []; body = term st }

(* ---------- Preuves ---------- *)

let rec proof st : proof =
  let l = loc st in
  match (peek st).tok with
  | LPAREN -> advance st; let p = proof st in expect st RPAREN; p
  | IDENT "conv" ->
      advance st;
      let f = term st in
      expect_kw st "by";
      { ploc = l; p = PConv (f, proof st) }
  | IDENT s when not (is_kw s) ->
      advance st;
      let tys =
        if accept st LBRACE then begin
          let ts = if is_tok st RBRACE then [] else comma_list st ty in
          expect st RBRACE; Some ts
        end else None in
      let insts =
        if accept st LBRACK then begin
          let is = if is_tok st RBRACK then [] else comma_list st inst in
          expect st RBRACK; Some is
        end else None in
      let brs =
        if accept st LPAREN then begin
          let bs = if is_tok st RPAREN then [] else comma_list st branch in
          expect st RPAREN; Some bs
        end else None in
      { ploc = l; p = PName (s, tys, insts, brs) }
  | t -> fail st "preuve attendue, « %s » trouvé" (show t)

and inst st =
  if is_tok st UNDERSCORE then (let l = loc st in advance st; IWild l) else IArg (arg st)

and branch st =
  if accept st BACKSLASH then begin
    let rec names acc = if accept st DOT then List.rev acc else names (ident st :: acc) in
    let ns = names [] in
    { bnames = ns; bproof = proof st }
  end else { bnames = []; bproof = proof st }

(* ---------- Déclarations ---------- *)

let premise st : premise =
  let ext = if accept st LBRACK then (let e = typed_names st in expect st RBRACK; e) else [] in
  let hyps = if is_tok st TURNSTILE then [] else comma_list st term in
  expect st TURNSTILE;
  let g = term st in
  { pext = ext; phyps = hyps; pgoal = g }

let hyp st : hyp =
  if is_ident st && (peek_at st 1).tok = COLON then begin
    let n = ident st in advance st; (Some n, term st)
  end else (None, term st)

(* [x : τ] h₁, … |- φ, ou φ *)
let statement st =
  if accept st LBRACK then begin
    let ctx = if is_tok st RBRACK then [] else typed_names st in
    expect st RBRACK;
    let hyps = if is_tok st TURNSTILE then [] else comma_list st hyp in
    expect st TURNSTILE;
    (ctx, hyps, term st)
  end else if is_tok st TURNSTILE then (advance st; ([], [], term st))
  else begin
    let first = hyp st in
    match (peek st).tok with
    | COMMA | TURNSTILE ->
        let rest = if accept st COMMA then comma_list st hyp else [] in
        expect st TURNSTILE;
        ([], first :: rest, term st)
    | _ ->
        (match first with
         | (Some (l, _), _) -> raise (Loc.Error (l, "hypothèse nommée sans « |- »"))
         | (None, f) -> ([], [], f))
  end

let bound st =
  match (peek st).tok with
  | INT k -> advance st; BFin k
  | IDENT ("omega" | "ω") -> advance st; BOmega
  | t -> fail st "borne attendue (entier ou omega), « %s » trouvé" (show t)

let decl st : decl =
  let l = loc st in
  match (peek st).tok with
  | IDENT "sort" -> advance st; DSort (ident st)
  | IDENT "symbol" ->
      advance st;
      let name = ident st in
      let ps = params st in
      expect st COLON;
      let sp = spec st in
      let gs = guards st in
      DSymbol { name; params = ps; spec = sp; guards = gs }
  | IDENT "conv" ->
      advance st;
      let name = ident st in
      let ps = params st in
      let mv = binders st in
      expect st COLON;
      let lhs = term st in
      expect st LEADSTO;
      let rhs = term st in
      let gs = guards st in
      DConv { name; params = ps; mvars = mv; lhs; rhs; guards = gs }
  | IDENT "order" ->
      advance st;
      expect st LPAREN;
      let n = bound st in
      expect st COMMA;
      let p = bound st in
      expect st RPAREN;
      DOrder (l, n, p)
  | IDENT "logic" ->
      advance st;
      let (l', s) = ident st in
      (match s with
       | "intuitionistic" -> DLogic (l, false)
       | "classical" -> DLogic (l, true)
       | _ -> raise (Loc.Error (l', "logique inconnue « " ^ s ^ " » (intuitionistic ou classical)")))
  | IDENT "def" ->
      advance st;
      let name = ident st in
      let ps = params st in
      let args = binders st in
      expect st COLON;
      let t = ty st in
      expect st DEFEQ;
      let body = term st in
      let gs = guards st in
      DDef ({ name; params = ps; args; ty = t; body; guards = gs } : def_r)
  | IDENT "axiom" ->
      advance st;
      let name = ident st in
      let ps = params st in
      let mv = binders st in
      expect st COLON;
      let f = term st in
      let gs = guards st in
      DAxiom { name; params = ps; mvars = mv; stmt = f; guards = gs }
  | IDENT "rule" ->
      advance st;
      let name = ident st in
      let ps = params st in
      let mv = binders st in
      expect st COLON;
      let prems =
        if is_tok st LONGARROW then []
        else begin
          let rec go acc =
            let p = premise st in
            if accept st SEMI then go (p :: acc) else List.rev (p :: acc)
          in go []
        end in
      expect st LONGARROW;
      let c = term st in
      let gs = guards st in
      DRule { name; params = ps; mvars = mv; prems; concl = c; guards = gs }
  | IDENT "theorem" ->
      advance st;
      let name = ident st in
      let ps = params st in
      let mv = binders st in
      expect st COLON;
      let (ctx, hyps, c) = statement st in
      let gs = guards st in
      expect_kw st "proof";
      let p = proof st in
      expect_kw st "qed";
      DTheorem ({ name; params = ps; mvars = mv; ctx; hyps; concl = c; proof = p; guards = gs } : theorem_r)
  | t -> fail st "déclaration attendue, « %s » trouvé" (show t)

let header st =
  let kind =
    if accept_kw st "sig" then KSig
    else if accept_kw st "theory" then KTheory
    else if accept_kw st "formal" then KFormal
    else fail st "« sig », « theory » ou « formal » attendu en tête de fichier" in
  let name = ident st in
  let on_ =
    match kind with
    | KSig -> None
    | _ -> expect_kw st "on"; Some (ident st) in
  let pkw = match kind with KFormal -> "uses" | _ -> "extends" in
  let parents = if accept_kw st pkw then comma_list st ident else [] in
  (kind, name, on_, parents)

let parse_file (path : string) (text : string) : file =
  let st = { toks = Lexer.tokenize path text; pos = 0 } in
  let (kind, fname, on_, parents) = header st in
  let rec go acc = if is_tok st EOF then List.rev acc else go (decl st :: acc) in
  let decls = go [] in
  { path; kind; fname; on_; parents; decls }

let read_file path =
  let ic = open_in_bin path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic; s

let parse_path path = parse_file path (read_file path)

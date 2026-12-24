(* Affichage des sortes et des termes de surface. *)

open Ast

let rec ty (t : Ast.ty) =
  match t.ty with
  | TyName x -> x
  | TyArr (a, b) ->
      let sa = match a.ty with TyArr _ -> "(" ^ ty a ^ ")" | _ -> ty a in
      sa ^ " -> " ^ ty b

(* niveaux : 0 quantificateurs, 1 <->, 2 ->, 3 \/, 4 /\, 5 ~, 6 =, 7 application, 8 atome *)
let rec term_at lvl (t : term) =
  let paren l s = if l < lvl then "(" ^ s ^ ")" else s in
  match t.t with
  | Var (x, tys, args) ->
      let tys = match tys with
        | None -> "" | Some ts -> "{" ^ String.concat ", " (List.map ty ts) ^ "}" in
      let args = match args with
        | None -> "" | Some a -> "(" ^ String.concat ", " (List.map arg a) ^ ")" in
      x ^ tys ^ args
  | Top -> "True"
  | Bot -> "False"
  | Fun ((_, x), a, b) -> paren 0 ("fun " ^ x ^ " : " ^ ty a ^ ". " ^ term_at 0 b)
  | All ((_, x), a, b) -> paren 0 ("forall " ^ x ^ " : " ^ ty a ^ ", " ^ term_at 0 b)
  | Ex ((_, x), a, b) -> paren 0 ("exists " ^ x ^ " : " ^ ty a ^ ", " ^ term_at 0 b)
  | Iff (a, b) -> paren 1 (term_at 2 a ^ " <-> " ^ term_at 2 b)
  | Imp (a, b) -> paren 2 (term_at 3 a ^ " -> " ^ term_at 2 b)
  | Or (a, b) -> paren 3 (term_at 4 a ^ " \\/ " ^ term_at 3 b)
  | And (a, b) -> paren 4 (term_at 5 a ^ " /\\ " ^ term_at 4 b)
  | Not a -> paren 5 ("~ " ^ term_at 5 a)
  | Eq (a, b) -> paren 6 (term_at 7 a ^ " = " ^ term_at 7 b)
  | App (f, u) -> paren 7 (term_at 7 f ^ " " ^ term_at 8 u)

and arg (a : Ast.arg) =
  match a.binders with
  | [] -> term_at 0 a.body
  | bs -> String.concat " " (List.map snd bs) ^ ". " ^ term_at 0 a.body

let term t = term_at 0 t

let rec spec (s : Ast.spec) =
  match s.sargs with
  | [] -> ty s.sres
  | a -> "[" ^ String.concat ", " (List.map spec a) ^ "] -> " ^ ty s.sres

(* (a b : N) (P : [N] -> O) : regroupe les noms consécutifs de même spécification *)
let binders (bs : Ast.binder list) =
  let rec go acc = function
    | [] -> List.rev acc
    | ((_, x), sp) :: r ->
        (match acc with
         | (xs, sp') :: acc' when spec sp' = spec sp -> go ((xs @ [x], sp') :: acc') r
         | _ -> go (([x], sp) :: acc) r) in
  String.concat " " (List.map (fun (xs, sp) -> "(" ^ String.concat " " xs ^ " : " ^ spec sp ^ ")") (go [] bs))

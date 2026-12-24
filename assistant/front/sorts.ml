(* Sortes pendant l'élaboration : sortes concrètes, paramètres de sorte d'un
   gabarit (Par i, la variable SV i du noyau) et inconnues à résoudre par
   unification (Meta). Grades et ordres, comme dans Free.v et Graded.v. *)

module K = Sfkernel.Kernel

type sty =
  | Base of string
  | O
  | Arr of sty * sty
  | Par of int
  | Meta of meta
and meta = { id : int; mutable v : sty option }

let counter = ref 0
let fresh () = incr counter; Meta { id = !counter; v = None }

let rec repr = function
  | Meta { v = Some s; _ } -> repr s
  | s -> s

let rec zonk s =
  match repr s with
  | Arr (a, b) -> Arr (zonk a, zonk b)
  | s -> s

let rec occurs m s =
  match repr s with
  | Meta m' -> m.id = m'.id
  | Arr (a, b) -> occurs m a || occurs m b
  | _ -> false

let rec to_string s =
  match repr s with
  | Base b -> b
  | O -> "O"
  | Par i -> Printf.sprintf "'%d" i
  | Meta m -> Printf.sprintf "?%d" m.id
  | Arr (a, b) ->
      let sa = match repr a with Arr _ -> "(" ^ to_string a ^ ")" | _ -> to_string a in
      sa ^ " -> " ^ to_string b

(* Avec les noms des paramètres de sorte. *)
let rec show names s =
  match repr s with
  | Par i when i < List.length names -> List.nth names i
  | Arr (a, b) ->
      let sa = match repr a with Arr _ -> "(" ^ show names a ^ ")" | _ -> show names a in
      sa ^ " -> " ^ show names b
  | s -> to_string s

exception Mismatch

let rec unify a b =
  match repr a, repr b with
  | Meta m, Meta m' when m.id = m'.id -> ()
  | Meta m, s | s, Meta m -> if occurs m s then raise Mismatch else m.v <- Some s
  | Base x, Base y when x = y -> ()
  | O, O -> ()
  | Par i, Par j when i = j -> ()
  | Arr (a1, b1), Arr (a2, b2) -> unify a1 a2; unify b1 b2
  | _ -> raise Mismatch

let unify_at loc names a b =
  try unify a b
  with Mismatch ->
    Loc.error loc "sorte %s attendue, %s trouvée" (show names (zonk a)) (show names (zonk b))

let rec concrete s =
  match repr s with
  | Base _ | O -> true
  | Arr (a, b) -> concrete a && concrete b
  | Par _ | Meta _ -> false

(* Vers les gabarits de sortes du noyau. *)
let rec to_sexp loc s : K.sexp =
  match repr s with
  | Base b -> K.SB b
  | O -> K.SOO
  | Arr (a, b) -> K.SArr (to_sexp loc a, to_sexp loc b)
  | Par i -> K.SV i
  | Meta _ -> Loc.error loc "sorte non déterminée (ajouter des paramètres de sorte {…})"

let rec of_sexp (ps : sty array) (e : K.sexp) : sty =
  match e with
  | K.SB b -> Base b
  | K.SOO -> O
  | K.SArr (a, b) -> Arr (of_sexp ps a, of_sexp ps b)
  | K.SV i -> if i < Array.length ps then ps.(i) else Par i

(* ---------- Spécifications ---------- *)

type spc = { dom : spc list; cod : sty }

let iota s = { dom = []; cod = s }

let rec spc_of_sspec ps (K.SSpec (d, c)) = { dom = List.map (spc_of_sspec ps) d; cod = of_sexp ps c }

let rec sspec_of_spc loc sp = K.SSpec (List.map (sspec_of_spc loc) sp.dom, to_sexp loc sp.cod)

(* Toutes les sortes d'une spécification. *)
let rec spc_sorts sp = sp.cod :: List.concat_map spc_sorts sp.dom

(* ---------- Grades et ordres ---------- *)

let chi q = if q = 0 then 0 else 1

let rec grade s =
  match repr s with
  | Base _ -> (0, 0)
  | O -> (0, 1)
  | Arr (a, b) ->
      let (m, q) = grade a and (m', q') = grade b in
      (max (m + 1) m', max (q + chi q) q')
  | Par _ | Meta _ -> invalid_arg "grade"

let ble m = function K.Fin n -> m <= n | K.Omega -> true
let blt m = function K.Fin n -> m < n | K.Omega -> true

let exists_at (n, p) s = let (m, q) = grade s in ble m n && ble q p
let quantifiable_at (n, p) s = let (m, q) = grade s in blt m n && blt q p

let show_bound = function K.Fin n -> string_of_int n | K.Omega -> "ω"
let show_order (n, p) = Printf.sprintf "(%s,%s)" (show_bound n) (show_bound p)
let show_grade (m, q) = Printf.sprintf "(%d,%d)" m q

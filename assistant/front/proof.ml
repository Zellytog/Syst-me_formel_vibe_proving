(* Élaboration des preuves (phase 6) : des termes de preuve de surface vers
   les preuves du noyau (Kernel.rproof), avec
   - la substitution héréditaire sur les termes bruts,
   - l'unification du premier ordre (et des motifs de Miller) pour les
     instances omises ou « _ »,
   - la recherche des certificats de conversion (β, δ, conversions de la
     signature) par normalisation des deux côtés.
   Le noyau extrait revérifie ensuite chaque preuve (Project). *)

open Ast
open Sorts
open Elab
module K = Sfkernel.Kernel

(* ---------- Termes internes ---------- *)

(* Comme les termes bruts du noyau, mais chaque argument porte le nombre de
   lieurs sous lesquels il vit (ce qui rend la substitution indépendante
   des spécifications), et avec des inconnues M (id, r, args) : r envoie le
   contexte de création de l'inconnue dans le contexte de l'occurrence. *)
type tm =
  | V of int * targ list
  | S of isym * targ list
  | M of int * (int -> int) * targ list
and targ = A of int * tm

(* ---------- Spécifications des symboles ---------- *)

let dom_of_sym (env : env) (f : isym) : spc list =
  match f with
  | IConst (c, ps) ->
      (match Hashtbl.find_opt env.syms c with
       | Some d -> (spc_of_sspec (Array.of_list ps) d.sdecl.K.sd_spec).dom
       | None -> failwith ("symbole inconnu " ^ c))
  | ILam (a, b) -> [ { dom = [ iota a ]; cod = b } ]
  | IApp (a, b) -> [ iota (Arr (a, b)); iota a ]
  | IImp | IAnd | IOr -> [ iota O; iota O ]
  | ITop | IBot -> []
  | IAll s | IEx s -> [ { dom = [ iota s ]; cod = O } ]
  | IEq s -> [ iota s; iota s ]

let sym_of_tsym ps : K.tsym -> isym = function
  | K.TConst (c, es) -> IConst (c, List.map (of_sexp ps) es)
  | K.TLam (a, b) -> ILam (of_sexp ps a, of_sexp ps b)
  | K.TApp (a, b) -> IApp (of_sexp ps a, of_sexp ps b)
  | K.TImp -> IImp | K.TAnd -> IAnd | K.TOr -> IOr | K.TTop -> ITop | K.TBot -> IBot
  | K.TAll s -> IAll (of_sexp ps s)
  | K.TEx s -> IEx (of_sexp ps s)
  | K.TEq s -> IEq (of_sexp ps s)

(* Termes du noyau (gabarits, à paramètres de sorte ps) vers termes internes. *)
let rec of_k env (ctx : spc list) ps (t : K.tsym K.rtm) : tm =
  match t with
  | K.Rvar (i, a) -> V (i, of_kargs env ctx ps (List.nth ctx i).dom a)
  | K.Rsym (f, a) ->
      let f = sym_of_tsym ps f in
      S (f, of_kargs env ctx ps (dom_of_sym env f) a)

and of_kargs env ctx ps doms a =
  match doms, a with
  | [], K.Rnil -> []
  | d :: ds, K.Rcons (u, r) ->
      A (List.length d.dom, of_k env (d.dom @ ctx) ps u) :: of_kargs env ctx ps ds r
  | _ -> failwith "of_k : arité"

let rec of_iterm env (ctx : spc list) (t : iterm) : tm =
  match t with
  | IVar (i, a) -> V (i, of_iargs env ctx (List.nth ctx i).dom a)
  | ISym (f, a) -> S (f, of_iargs env ctx (dom_of_sym env f) a)

and of_iargs env ctx doms a =
  List.map2 (fun d u -> A (List.length d.dom, of_iterm env (d.dom @ ctx) u)) doms a

exception Unsolved

let rec to_k loc (t : tm) : K.tsym K.rtm =
  match t with
  | V (i, a) -> K.Rvar (i, to_kargs loc a)
  | S (f, a) -> K.Rsym (to_tsym loc f, to_kargs loc a)
  | M _ -> raise Unsolved

and to_kargs loc = function
  | [] -> K.Rnil
  | A (_, u) :: r -> K.Rcons (to_k loc u, to_kargs loc r)

(* η-expansé de la variable i de spécification sp. *)
let rec eta_tm i (sp : spc) =
  let k = List.length sp.dom in
  V (i + k, List.mapi (fun j sj -> A (List.length sj.dom, eta_tm j sj)) sp.dom)

(* ---------- Substitution héréditaire ---------- *)

type entry = Ren of int | Tm of targ

let rec sub (s : int -> entry) (t : tm) : tm =
  match t with
  | V (i, a) ->
      let a' = List.map (sub_arg s) a in
      (match s i with Ren j -> V (j, a') | Tm u -> inst u a')
  | S (f, a) -> S (f, List.map (sub_arg s) a)
  | M (id, r, a) ->
      let a' = List.map (sub_arg s) a in
      M (id, (fun j -> match s (r j) with Ren x -> x | Tm _ -> failwith "sub : inconnue"), a')

and sub_arg s (A (n, u)) = A (n, sub (lift n s) u)

and lift n s i = if i < n then Ren i else shift n (s (i - n))

and shift n = function
  | Ren j -> Ren (j + n)
  | Tm (A (m, u)) -> Tm (A (m, rename (fun j -> if j < m then j else j + n) u))

and rename f t = sub (fun i -> Ren (f i)) t

(* (x₁ … xₙ. u)(a₁, …, aₙ) *)
and inst (A (n, u)) a =
  if List.length a <> n then failwith "inst : arité";
  let arr = Array.of_list a in
  sub (fun i -> if i < n then Tm arr.(i) else Ren (i - n)) u

(* Substitution des métavariables d'un gabarit par le vecteur v. *)
let vec_env (v : targ list) =
  let arr = Array.of_list v in
  let n = Array.length arr in
  fun i -> if i < n then Tm arr.(i) else Ren (i - n)

(* ---------- Inconnues ---------- *)

type minfo = { mlen : int; mutable msol : targ option; mdesc : string; mshort : string; mloc : Loc.t }

let metas : (int, minfo) Hashtbl.t = Hashtbl.create 64
let mcount = ref 0

let new_meta ?(short = "") len desc loc =
  incr mcount;
  let short = if short = "" then string_of_int !mcount else short in
  Hashtbl.replace metas !mcount { mlen = len; msol = None; mdesc = desc; mshort = short; mloc = loc };
  !mcount

(* Une inconnue pour une métavariable de spécification sp, dans un contexte
   de longueur len : x₁ … xₖ. M(x₁, …, xₖ). *)
let meta_arg ?short len desc loc (sp : spc) =
  let k = List.length sp.dom in
  let id = new_meta ?short len desc loc in
  (id, A (k, M (id, (fun j -> j + k), List.mapi (fun j sj -> A (List.length sj.dom, eta_tm j sj)) sp.dom)))

let inst_meta (A (k, u)) r a =
  let u' = rename (fun j -> if j < k then j else r (j - k) + k) u in
  inst (A (k, u')) a

let rec ztm t =
  match t with
  | V (i, a) -> V (i, List.map zarg a)
  | S (f, a) -> S (f, List.map zarg a)
  | M (id, r, a) ->
      (match (Hashtbl.find metas id).msol with
       | Some s -> ztm (inst_meta s r (List.map zarg a))
       | None -> M (id, r, List.map zarg a))

and zarg (A (n, u)) = A (n, ztm u)

let rec has_meta = function
  | V (_, a) | S (_, a) -> List.exists (fun (A (_, u)) -> has_meta u) a
  | M _ -> true

(* ---------- Égalité et unification ---------- *)

let zsym = function
  | IConst (c, ps) -> IConst (c, List.map zonk ps)
  | ILam (a, b) -> ILam (zonk a, zonk b)
  | IApp (a, b) -> IApp (zonk a, zonk b)
  | IAll s -> IAll (zonk s)
  | IEx s -> IEx (zonk s)
  | IEq s -> IEq (zonk s)
  | f -> f

let rec sty_eq a b =
  match repr a, repr b with
  | Base x, Base y -> x = y
  | O, O -> true
  | Par i, Par j -> i = j
  | Meta m, Meta m' -> m.id = m'.id
  | Arr (a1, b1), Arr (a2, b2) -> sty_eq a1 a2 && sty_eq b1 b2
  | _ -> false

let sym_eq f g =
  match f, g with
  | IConst (c, ps), IConst (d, qs) ->
      c = d && List.length ps = List.length qs && List.for_all2 sty_eq ps qs
  | ILam (a, b), ILam (c, d) | IApp (a, b), IApp (c, d) -> sty_eq a c && sty_eq b d
  | IAll s, IAll t | IEx s, IEx t | IEq s, IEq t -> sty_eq s t
  | IImp, IImp | IAnd, IAnd | IOr, IOr | ITop, ITop | IBot, IBot -> true
  | _ -> false

let rec tm_eq a b =
  match a, b with
  | V (i, x), V (j, y) -> i = j && args_eq x y
  | S (f, x), S (g, y) -> sym_eq f g && args_eq x y
  | _ -> false

and args_eq x y =
  List.length x = List.length y
  && List.for_all2 (fun (A (n, u)) (A (m, v)) -> n = m && tm_eq u v) x y

exception Fail
exception Postpone

let unify_sym f g =
  try
    match f, g with
    | IConst (c, ps), IConst (d, qs) ->
        if c <> d || List.length ps <> List.length qs then raise Fail;
        List.iter2 Sorts.unify ps qs
    | ILam (a, b), ILam (c, d) | IApp (a, b), IApp (c, d) -> Sorts.unify a c; Sorts.unify b d
    | IAll s, IAll t | IEx s, IEx t | IEq s, IEq t -> Sorts.unify s t
    | IImp, IImp | IAnd, IAnd | IOr, IOr | ITop, ITop | IBot, IBot -> ()
    | _ -> raise Fail
  with Sorts.Mismatch -> raise Fail

(* L'argument est-il l'η-expansé d'une variable ? Rend son indice. *)
let rec eta_var (A (n, t)) =
  match t with
  | V (y, a) when y >= n ->
      let ok = List.for_all (fun x -> x) (List.mapi (fun j b -> eta_var b = Some j) a) in
      if ok then Some (y - n) else None
  | _ -> None

(* M(id, r, a) := t, si a est une liste de variables distinctes (motif). *)
let solve id r a t =
  let info = Hashtbl.find metas id in
  let xs = List.map eta_var a in
  if List.exists Option.is_none xs then raise Postpone;
  let xs = List.map Option.get xs in
  let rec distinct = function [] -> true | x :: r -> not (List.mem x r) && distinct r in
  if not (distinct xs) then raise Postpone;
  let k = List.length xs in
  let inv z =
    let rec pos m = function [] -> None | x :: r -> if x = z then Some m else pos (m + 1) r in
    match pos 0 xs with
    | Some m -> m
    | None ->
        let rec f j = if j >= info.mlen then raise Fail else if r j = z then k + j else f (j + 1) in
        f 0 in
  let rec go d t =
    match t with
    | V (z, b) ->
        let b' = List.map (go_arg d) b in
        if z < d then V (z, b') else V (inv (z - d) + d, b')
    | S (f, b) -> S (f, List.map (go_arg d) b)
    | M (id', r', b) ->
        (match (Hashtbl.find metas id').msol with
         | Some s -> go d (inst_meta s r' b)
         | None -> if id' = id then raise Fail else raise Postpone)
  and go_arg d (A (n, u)) = A (n, go (d + n) u) in
  info.msol <- Some (A (k, go 0 t))

let rec head_inst t =
  match t with
  | M (id, r, a) ->
      (match (Hashtbl.find metas id).msol with
       | Some s -> head_inst (inst_meta s r a)
       | None -> t)
  | _ -> t

let rec unify pp a b =
  match head_inst a, head_inst b with
  | (M (id, r, x) as a), b | b, (M (id, r, x) as a) ->
      (try solve id r x b with Postpone -> pp := (a, b) :: !pp)
  | V (i, x), V (j, y) ->
      if i <> j || List.length x <> List.length y then raise Fail;
      List.iter2 (unify_arg pp) x y
  | S (f, x), S (g, y) ->
      unify_sym f g;
      if List.length x <> List.length y then raise Fail;
      List.iter2 (unify_arg pp) x y
  | _ -> raise Fail

and unify_arg pp (A (n, u)) (A (m, v)) =
  if n <> m then raise Fail;
  unify pp u v

(* Reprend les contraintes en attente (quelques passes suffisent : chaque
   passe propage les solutions trouvées par la précédente). *)
let resolve pp =
  let rec loop n =
    if !pp <> [] && n > 0 then begin
      let cs = !pp in
      pp := [];
      List.iter (fun (a, b) -> unify pp (ztm a) (ztm b)) cs;
      loop (n - 1)
    end in
  loop 5

(* ---------- Affichage ---------- *)

let rec ty_ast pnames (s : sty) : Ast.ty =
  let mk t = { tyloc = Loc.dummy; ty = t } in
  match repr s with
  | Arr (a, b) -> mk (TyArr (ty_ast pnames a, ty_ast pnames b))
  | Meta _ -> mk (TyName "_")
  | s -> mk (TyName (Sorts.show pnames s))

let fresh_name used =
  let base = [ "x"; "y"; "z"; "u"; "v"; "w" ] in
  let rec go i =
    let cands = List.map (fun b -> if i = 0 then b else b ^ string_of_int i) base in
    match List.find_opt (fun c -> not (List.mem c used)) cands with
    | Some c -> c
    | None -> go (i + 1) in
  go 0

let rec to_ast env pnames (names : string list) (t : tm) : Ast.term =
  let mk t = { loc = Loc.dummy; t } in
  let args a =
    List.map (fun (A (n, u)) ->
        let rec gen k used acc = if k = 0 then List.rev acc
          else let x = fresh_name used in gen (k - 1) (x :: used) (x :: acc) in
        let bs = gen n names [] in
        { binders = List.map (fun x -> (Loc.dummy, x)) bs; body = to_ast env pnames (bs @ names) u }) a in
  let bind1 (A (_, u)) =
    let x = fresh_name names in
    (x, to_ast env pnames (x :: names) u) in
  let sub u = to_ast env pnames names u in
  match t with
  | V (i, a) ->
      let x = match List.nth_opt names i with Some x -> x | None -> "#" ^ string_of_int i in
      mk (Var (x, None, (if a = [] then None else Some (args a))))
  | M (id, _, a) ->
      let x = "?" ^ (Hashtbl.find metas id).mshort in
      mk (Var (x, None, (if a = [] then None else Some (args a))))
  | S (f, a) ->
      (match f, a with
       | IConst (c, _), _ ->
           mk (Var (c, None, (if a = [] then None else Some (args a))))
       | ILam (s, _), [ b ] -> let (x, b) = bind1 b in mk (Fun ((Loc.dummy, x), ty_ast pnames s, b))
       | IApp _, [ A (_, f); A (_, u) ] -> mk (App (sub f, sub u))
       | IImp, [ A (_, a); A (_, S (IBot, [])) ] -> mk (Not (sub a))
       | IImp, [ A (_, a); A (_, b) ] -> mk (Imp (sub a, sub b))
       | IAnd, [ A (_, a); A (_, b) ] -> mk (And (sub a, sub b))
       | IOr, [ A (_, a); A (_, b) ] -> mk (Or (sub a, sub b))
       | ITop, _ -> mk Top
       | IBot, _ -> mk Bot
       | IAll s, [ b ] -> let (x, b) = bind1 b in mk (All ((Loc.dummy, x), ty_ast pnames s, b))
       | IEx s, [ b ] -> let (x, b) = bind1 b in mk (Ex ((Loc.dummy, x), ty_ast pnames s, b))
       | IEq _, [ A (_, a); A (_, b) ] -> mk (Eq (sub a, sub b))
       | _ -> mk (Var ("?", None, None)))

let show env pnames names t = Pp.term (to_ast env pnames names (ztm t))

(* ---------- Conversion : normalisation avec certificat ---------- *)

type cert =
  | Refl
  | CRule of string * sty list * targ list * bool
  | CSym of cert
  | CTrans of tm * cert * cert
  | CCong of cert list

let mk_trans m c1 c2 =
  match c1, c2 with
  | Refl, c | c, Refl -> c
  | _ -> CTrans (m, c1, c2)

let mk_sym = function Refl -> Refl | c -> CSym c

let mk_cong cs = if List.for_all (function Refl -> true | _ -> false) cs then Refl else CCong cs

let rec to_kcert loc (c : cert) : (K.tsym, K.tname) K.ccert =
  match c with
  | Refl -> K.Cc_refl
  | CRule (nm, ps, v, dir) ->
      K.Cc_rule ((nm, List.map (to_sexp loc) ps), to_kargs loc v, dir)
  | CSym c -> K.Cc_sym (to_kcert loc c)
  | CTrans (m, c1, c2) -> K.Cc_trans (to_k loc m, to_kcert loc c1, to_kcert loc c2)
  | CCong cs ->
      K.Cc_cong (List.fold_right (fun c acc -> K.Cc_cons (to_kcert loc c, acc)) cs K.Cc_nil)

(* Une conversion modulo (déclarée dans un formal, prouvée par ⇔) : son
   gabarit, et les deux théorèmes lhs ⊢ rhs et rhs ⊢ lhs. Elle n'est pas
   une conversion du noyau : chaque pas est compilé en preuve. *)
type modconv = {
  mc_tpl : K.ctemplate;
  mc_l2r : string;
  mc_r2l : string;
}

(* Le contexte des conversions : symboles, conversions, ordre, conversions
   modulo. *)
type cenv = { cv_env : env; cv_convs : K.ctemplate list; cv_order : order;
              cv_mods : modconv list }

let head_key_k (t : K.tsym K.rtm) =
  match t with
  | K.Rsym (K.TConst (c, _), _) -> Some ("c:" ^ c)
  | K.Rsym (K.TApp _, _) -> Some "app"
  | K.Rsym (K.TLam _, _) -> Some "lam"
  | K.Rsym (K.TImp, _) -> Some "imp"
  | K.Rsym (K.TAnd, _) -> Some "and"
  | K.Rsym (K.TOr, _) -> Some "or"
  | K.Rsym (K.TTop, _) -> Some "top"
  | K.Rsym (K.TBot, _) -> Some "bot"
  | K.Rsym (K.TAll _, _) -> Some "all"
  | K.Rsym (K.TEx _, _) -> Some "ex"
  | K.Rsym (K.TEq _, _) -> Some "eq"
  | K.Rvar _ -> None

let head_key (t : tm) =
  match t with
  | S (IConst (c, _), _) -> Some ("c:" ^ c)
  | S (IApp _, _) -> Some "app"
  | S (ILam _, _) -> Some "lam"
  | S (IImp, _) -> Some "imp"
  | S (IAnd, _) -> Some "and"
  | S (IOr, _) -> Some "or"
  | S (ITop, _) -> Some "top"
  | S (IBot, _) -> Some "bot"
  | S (IAll _, _) -> Some "all"
  | S (IEx _, _) -> Some "ex"
  | S (IEq _, _) -> Some "eq"
  | _ -> None

let guard_ok order ps (g : K.guard) =
  match g with
  | K.GData e ->
      let s = zonk (of_sexp ps e) in
      not (concrete s) || snd (grade s) = 0
  | K.GQuant e ->
      let s = zonk (of_sexp ps e) in
      not (concrete s) || quantifiable_at order s

(* Un pas de réécriture à la racine de t (contexte de longueur len). *)
let step cv len (t : tm) : (tm * cert) option =
  let key = head_key t in
  let try_one (ct : K.ctemplate) =
    let kl = head_key_k ct.K.ct_lhs in
    if kl <> None && kl <> key then None
    else begin
      let ps = Array.init ct.K.ct_arity (fun _ -> fresh ()) in
      let ctxs = List.map (spc_of_sspec ps) ct.K.ct_ctx in
      let lhs = of_k cv.cv_env ctxs ps ct.K.ct_lhs in
      let ms = List.map (meta_arg len "" Loc.dummy) ctxs in
      let lhs' = sub (vec_env (List.map snd ms)) lhs in
      let pp = ref [] in
      match unify pp lhs' t; resolve pp with
      | exception (Fail | Postpone) -> None
      | () ->
          if !pp <> [] then None
          else
            let sols = List.map (fun (id, _) -> (Hashtbl.find metas id).msol) ms in
            if List.exists Option.is_none sols then None
            else
              let v = List.map (fun s -> zarg (Option.get s)) sols in
              let psl = List.map zonk (Array.to_list ps) in
              let rec no_meta s = match repr s with
                | Meta _ -> false | Arr (a, b) -> no_meta a && no_meta b | _ -> true in
              if not (List.for_all no_meta psl) then None
              else if not (List.for_all (guard_ok cv.cv_order ps) ct.K.ct_guards) then None
              else
                let rhs = of_k cv.cv_env ctxs ps ct.K.ct_rhs in
                let t' = ztm (sub (vec_env v) rhs) in
                Some (t', CRule (ct.K.ct_name, psl, v, true))
    end in
  List.find_map try_one cv.cv_convs

let fuel = ref 0

exception Too_long

let rec norm cv len (t : tm) : tm * cert =
  match t with
  | V (i, a) ->
      let (a', cs) = norm_args cv len a in
      (V (i, a'), mk_cong cs)
  | S (f, a) ->
      let (a', cs) = norm_args cv len a in
      let t1 = S (f, a') and c1 = mk_cong cs in
      (match step cv len t1 with
       | None -> (t1, c1)
       | Some (t2, c2) ->
           decr fuel;
           if !fuel <= 0 then raise Too_long;
           let (t3, c3) = norm cv len t2 in
           (t3, mk_trans t1 c1 (mk_trans t2 c2 c3)))
  | M _ -> raise Unsolved

and norm_args cv len a =
  let l = List.map (fun (A (n, u)) ->
      let (u', c) = norm cv (len + n) u in (A (n, u'), c)) a in
  (List.map fst l, List.map snd l)

(* Un certificat de a vers b, ou les deux formes normales et leurs
   certificats (a ~ na, b ~ nb). *)
let conv_cert cv len a b : (cert, (tm * cert) * (tm * cert)) result =
  if tm_eq a b then Ok Refl
  else begin
    fuel := 100_000;
    let (na, ca) = norm cv len a in
    let (nb, cb) = norm cv len b in
    if tm_eq na nb then Ok (mk_trans na ca (mk_sym cb)) else Error ((na, ca), (nb, cb))
  end

(* ---------- Conversions modulo, aux positions logiques ---------- *)

(* Un pas : le terme entier avant et après, le chemin (indices des
   arguments, à travers ∧, ∨, ⇒, ∀, ∃ seulement), la conversion, ses sortes
   et son instance (dans le contexte du trou). *)
type mstep = {
  ms_before : tm;
  ms_after : tm;
  ms_path : int list;
  ms_conv : modconv;
  ms_sorts : sty list;
  ms_inst : targ list;
}

let mfuel = ref 0

(* Forme normale modulo, par réécriture la plus interne d'abord aux positions
   logiques ; les pas, du premier au dernier. *)
let rec mnorm cv len (t : tm) : tm * mstep list =
  let wrap f j (s : mstep) =
    { s with ms_before = f s.ms_before; ms_after = f s.ms_after; ms_path = j :: s.ms_path } in
  let (t1, steps1) =
    match t with
    | S ((IAnd | IOr | IImp) as f, [ A (0, a); A (0, b) ]) ->
        let (a', sa) = mnorm cv len a in
        let sa = List.map (wrap (fun x -> S (f, [ A (0, x); A (0, b) ])) 0) sa in
        let (b', sb) = mnorm cv len b in
        let sb = List.map (wrap (fun x -> S (f, [ A (0, a'); A (0, x) ])) 1) sb in
        (S (f, [ A (0, a'); A (0, b') ]), sa @ sb)
    | S ((IAll _ | IEx _) as f, [ A (1, b) ]) ->
        let (b', sb) = mnorm cv (len + 1) b in
        (S (f, [ A (1, b') ]), List.map (wrap (fun x -> S (f, [ A (1, x) ])) 0) sb)
    | _ -> (t, []) in
  let cv' = { cv with cv_convs = List.map (fun m -> m.mc_tpl) cv.cv_mods } in
  match step cv' len t1 with
  | None -> (t1, steps1)
  | Some (t2, CRule (nm, ps, v, _)) ->
      decr mfuel;
      if !mfuel <= 0 then raise Too_long;
      let mc = List.find (fun m -> m.mc_tpl.K.ct_name = nm) cv.cv_mods in
      let s = { ms_before = t1; ms_after = t2; ms_path = []; ms_conv = mc; ms_sorts = ps; ms_inst = v } in
      let (t3, steps3) = mnorm cv len t2 in
      (t3, steps1 @ [ s ] @ steps3)
  | Some _ -> (t1, steps1)

type kproof0 = (K.tsym, (K.tsym, K.tname) K.ccert, K.tname) K.rproof

(* La preuve du membre « cible » d'un pas à partir d'une preuve src de son
   membre « source » : rev = false, de avant vers après ; rev = true, en
   sens inverse. Descente le long du chemin par les règles de congruence
   cong_* (règles dérivées à prémisses locales) ; au trou, le théorème
   lhs ⊢ rhs ou rhs ⊢ lhs de la conversion. *)
let rec ent loc (s : mstep) path before after rev (src : kproof0) : kproof0 =
  let (sv, tg) = if rev then (after, before) else (before, after) in
  let one x = K.Pcons (x, K.Pnil) in
  match path, sv, tg with
  | [], _, _ ->
      let thm = if rev then s.ms_conv.mc_r2l else s.ms_conv.mc_l2r in
      K.Prule ((thm, List.map (to_sexp loc) s.ms_sorts), to_kargs loc s.ms_inst, one src)
  | j :: rest, S (f, [ A (_, s0); A (_, s1) ]), S (_, [ A (_, t0); A (_, t1) ])
    when (match f with IAnd | IOr | IImp -> true | _ -> false) ->
      let (b0, b1) = match before, after with
        | S (_, [ A (_, x0); A (_, x1) ]), S (_, [ A (_, y0); A (_, y1) ]) ->
            if j = 0 then (x0, y0) else (x1, y1)
        | _ -> assert false in
      let fname = match f with IAnd -> "and" | IOr -> "or" | _ -> "imp" in
      let k x = K.Rcons (to_k loc x, K.Rnil) in
      let cat a b = let rec go = function K.Rnil -> b | K.Rcons (u, r) -> K.Rcons (u, go r) in go a in
      if j = 0 then begin
        (* cible A op B, source A' op B ; imp : contravariant *)
        let rev' = if f = IImp then not rev else rev in
        let step = ent loc s rest b0 b1 rev' (K.Pax 0) in
        K.Prule (("cong_" ^ fname ^ "_l", []), cat (k t0) (cat (k s0) (k t1)),
                 K.Pcons (step, one src))
      end else begin
        let step = ent loc s rest b0 b1 rev (K.Pax 0) in
        K.Prule (("cong_" ^ fname ^ "_r", []), cat (k t0) (cat (k t1) (k s1)),
                 K.Pcons (step, one src))
      end
  | 0 :: rest, S (((IAll so | IEx so) as f), [ A (_, sb) ]), S (_, [ A (_, tb) ]) ->
      let (b0, b1) = match before, after with
        | S (_, [ A (_, x) ]), S (_, [ A (_, y) ]) -> (x, y)
        | _ -> assert false in
      let fname = match f with IAll _ -> "all" | _ -> "ex" in
      let step = ent loc s rest b0 b1 rev (K.Pax 0) in
      K.Prule (("cong_" ^ fname, [ to_sexp loc so ]),
               K.Rcons (to_k loc tb, K.Rcons (to_k loc sb, K.Rnil)),
               K.Pcons (step, one src))
  | _ -> failwith "ent : chemin"

(* De a (prouvé par p) vers b : C-normalisation, puis les pas modulo de
   na vers m, puis en sens inverse de m vers nb, puis C-conversion. *)
let modulo_bridge loc a ((na, ca), (nb, cb)) cv len : (kproof0 -> kproof0, tm * tm) result =
  if cv.cv_mods = [] then Error (na, nb)
  else begin
    mfuel := 10_000;
    let (ma, sa) = mnorm cv len na in
    let (mb, sb) = mnorm cv len nb in
    if not (tm_eq ma mb) then Error (ma, mb)
    else Ok (fun p ->
        let p1 = if ca = Refl then p else K.Pconv (to_kcert loc ca, to_k loc a, p) in
        let p2 = List.fold_left (fun q s -> ent loc s s.ms_path s.ms_before s.ms_after false q) p1 sa in
        let p3 = List.fold_left (fun q s -> ent loc s s.ms_path s.ms_before s.ms_after true q) p2
            (List.rev sb) in
        if cb = Refl then p3 else K.Pconv (to_kcert loc (mk_sym cb), to_k loc nb, p3))
  end

(* ---------- Règles ---------- *)

type rinfo = {
  r_name : string;
  r_arity : int;
  r_guards : K.guard list;
  r_ctx : K.sspec list;
  r_prems : (K.sspec list * K.tsym K.rtm list * K.tsym K.rtm) list;
  r_concl : K.tsym K.rtm;
  r_mnames : string list;            (* noms des métavariables, si connus *)
  r_loc : (sty array * int) option;
  (* prémisse locale d'une règle dérivée : les sortes du théorème, et la
     longueur de son contexte Θ (les variables de Θ restent fixes) *)
}

let rinfo_of_template (r : K.rtemplate) =
  { r_name = r.K.rt_name; r_arity = r.K.rt_arity; r_guards = r.K.rt_guards;
    r_ctx = r.K.rt_ctx;
    r_prems = List.map (fun p -> (p.K.tp_ext, p.K.tp_hyps, p.K.tp_goal)) r.K.rt_prems;
    r_concl = r.K.rt_concl;
    r_mnames = (match r.K.rt_name with
        | "imp_I" | "imp_E" | "and_I" | "and_E1" | "and_E2" | "or_I1" | "or_I2" -> [ "A"; "B" ]
        | "or_E" -> [ "A"; "B"; "C" ]
        | "bot_E" | "em" -> [ "A" ]
        | "all_I" -> [ "P" ]
        | "all_E" | "ex_I" -> [ "P"; "t" ]
        | "ex_E" -> [ "P"; "C" ]
        | "eq_refl" -> [ "t" ]
        | "eq_subst" -> [ "P"; "t1"; "t2" ]
        | _ -> []);
    r_loc = None }

let rinfo_of_thm (t : thm) =
  { r_name = t.th_name; r_arity = List.length t.th_pnames; r_guards = t.th_guards;
    r_ctx = t.th_ctx;
    r_prems = List.map (fun h -> ([], [], h)) t.th_hyps
              @ List.map (fun (_, p) -> (p.K.tp_ext, p.K.tp_hyps, p.K.tp_goal)) t.th_lprems;
    r_concl = t.th_concl; r_mnames = t.th_ctxnames; r_loc = None }

(* Une prémisse locale vue comme une règle : ses variables propres sont les
   instances, ses hypothèses les prémisses, Θ reste fixe. *)
let rinfo_of_local ps ntheta (x, (p : K.tpremise)) =
  { r_name = x; r_arity = 0; r_guards = []; r_ctx = p.K.tp_ext;
    r_prems = List.map (fun h -> ([], [], h)) p.K.tp_hyps;
    r_concl = p.K.tp_goal; r_mnames = []; r_loc = Some (ps, ntheta) }

(* ---------- Élaboration des preuves ---------- *)

type genv = {
  g_env : env;
  g_st : st;
  g_rules : (string, rinfo) Hashtbl.t;
  g_cv : cenv;
  g_pnames : string list;
  g_locals : (string, rinfo) Hashtbl.t;
  g_theta : spc list;                  (* Θ, pour les prémisses locales *)
}

let find_rule g x =
  match Hashtbl.find_opt g.g_locals x with
  | Some r -> Some r
  | None -> Hashtbl.find_opt g.g_rules x

type pctx = {
  vars : (string * spc) list;          (* la position est l'indice *)
  hyps : (string option * tm) list;    (* la position est l'indice de Pax *)
}

type kproof = (K.tsym, (K.tsym, K.tname) K.ccert, K.tname) K.rproof

let specs pc = List.map snd pc.vars
let names pc = List.map fst pc.vars
let showp g pc t = show g.g_env g.g_pnames (names pc) t

(* Les sortes utilisées par un terme (pour l'ordre minimal de la preuve). *)
let rec scan g loc (ctx : spc list) (t : tm) =
  match t with
  | V (i, a) -> scan_args g loc ctx (List.nth ctx i).dom a
  | S (f, a) ->
      let st = g.g_st in
      (match f with
       | IConst (c, ps) ->
           (match Hashtbl.find_opt g.g_env.syms c with
            | Some d -> use_spc st loc (spc_of_sspec (Array.of_list ps) d.sdecl.K.sd_spec)
            | None -> ())
       | ILam (a, b) -> use st loc a; use st loc b; use st loc (Arr (a, b))
       | IApp (a, b) -> use st loc (Arr (a, b))
       | IAll s | IEx s | IEq s -> use st loc s; quant st loc s
       | _ -> ());
      scan_args g loc ctx (dom_of_sym g.g_env f) a
  | M _ -> ()

and scan_args g loc ctx doms a =
  List.iter2 (fun (d : spc) (A (_, u)) -> scan g loc (d.dom @ ctx) u) doms a

let find_hyp pc x =
  let rec go i = function
    | [] -> None
    | (Some y, t) :: _ when y = x -> Some (i, t)
    | _ :: r -> go (i + 1) r in
  go 0 pc.hyps

(* La règle instanciée : sortes, spécifications des métavariables. *)
let rule_sorts g loc (r : rinfo) tys =
  match r.r_loc, tys with
  | Some _, Some _ -> Loc.error loc "« %s » est une prémisse locale : pas de paramètre de sorte" r.r_name
  | Some (ps, _), None -> ps
  | None, tys ->
  match tys with
  | Some ts ->
      if List.length ts <> r.r_arity then
        Loc.error loc "« %s » attend %d paramètre(s) de sorte, %d donné(s)" r.r_name r.r_arity
          (List.length ts);
      Array.of_list (List.map (elab_ty g.g_st) ts)
  | None -> Array.init r.r_arity (fun _ -> fresh ())

let mname (r : rinfo) i =
  match List.nth_opt r.r_mnames i with
  | Some x -> Printf.sprintf "« %s » (instance n°%d de « %s »)" x (i + 1) r.r_name
  | None -> Printf.sprintf "l'instance n°%d de « %s »" (i + 1) r.r_name

(* Le vecteur d'instances : les arguments donnés, des inconnues pour « _ ». *)
let inst_vector g pc loc (r : rinfo) ctxs insts =
  let n = List.length ctxs in
  let insts =
    match insts with
    | None -> List.init n (fun _ -> IWild loc)
    | Some l ->
        if List.length l <> n then
          Loc.error loc "« %s » attend %d instance(s), %d donnée(s)" r.r_name n (List.length l);
        l in
  let len = List.length pc.vars in
  List.mapi (fun i (sp, ins) ->
      match ins with
      | IArg a ->
          let it = check_arg g.g_st pc.vars sp a in
          let k = List.length sp.dom in
          let u = of_iterm g.g_env (sp.dom @ specs pc) it in
          scan g a.body.loc (sp.dom @ specs pc) u;
          (None, A (k, u))
      | IWild l ->
          let short = match List.nth_opt r.r_mnames i with Some x -> x | None -> string_of_int (i + 1) in
          let (id, a) = meta_arg ~short len (mname r i) l sp in
          (Some id, a))
    (List.combine ctxs insts)

(* Conclusion et prémisses instanciées (dans le contexte de la preuve). *)
let instantiate g len (r : rinfo) ps ctxs v =
  let env = match r.r_loc with
    | None -> vec_env v
    | Some (_, nth) ->
        (* contexte de la prémisse : ext puis Θ ; ici : len variables dont Θ en dernier *)
        let arr = Array.of_list v in
        let n = Array.length arr in
        fun i -> if i < n then Tm arr.(i) else Ren (i - n + (len - nth)) in
  let ctxs_full = match r.r_loc with
    | None -> ctxs
    | Some (_, _) -> ctxs @ g.g_theta in
  let ctxs = ctxs_full in
  let concl = sub env (of_k g.g_env ctxs ps r.r_concl) in
  let prems = List.map (fun (ext, hyps, goal) ->
      let ext = List.map (spc_of_sspec ps) ext in
      let c = ext @ ctxs in
      let e = lift (List.length ext) env in
      (ext, List.map (fun h -> sub e (of_k g.g_env c ps h)) hyps, sub e (of_k g.g_env c ps goal)))
      r.r_prems in
  (concl, prems)

let not_conv g pc loc what a b (na, nb) =
  let sa = showp g pc a and sb = showp g pc b in
  let sna = showp g pc na and snb = showp g pc nb in
  if sa = sna && sb = snb then
    Loc.error loc "%s « %s », mais le but est « %s » (formules non convertibles)" what sa sb
  else
    Loc.error loc "%s « %s », mais le but est « %s » (formes normales différentes : « %s » et « %s »)"
      what sa sb sna snb

(* Une preuve de b à partir d'une preuve de a : conversion du noyau, ou,
   si les formes normales diffèrent, conversions modulo compilées. *)
let conv_or_error g pc loc what a b : kproof -> kproof =
  let len = List.length pc.vars in
  match conv_cert g.g_cv len a b with
  | Ok Refl -> fun p -> p
  | Ok c -> fun p -> K.Pconv (to_kcert loc c, to_k loc a, p)
  | Error ((na, _), (nb, _) as nfs) ->
      (match modulo_bridge loc a nfs g.g_cv len with
       | Ok f -> f
       | Error (ma, mb) ->
           if g.g_cv.cv_mods = [] then not_conv g pc loc what a b (na, nb)
           else
             Loc.error loc "%s « %s », mais le but est « %s » : formes normales différentes même modulo les conversions des formal utilisés (appliquées aux positions logiques seulement : sous ∧, ∨, ⇒, ¬, ∀, ∃) : « %s » et « %s »"
               what (showp g pc a) (showp g pc b) (showp g pc ma) (showp g pc mb)
       | exception Too_long -> Loc.error loc "normalisation modulo trop longue (plus de 10 000 pas)")
  | exception Too_long -> Loc.error loc "normalisation trop longue (plus de 100 000 pas)"

let rec prove g pc (goal : tm) (p : proof) : kproof =
  let loc = p.ploc in
  scan g loc (specs pc) goal;
  match p.p with
  | PConv (f, q) ->
      let fi = form g.g_st pc.vars f in
      let ft = of_iterm g.g_env (specs pc) fi in
      scan g f.loc (specs pc) ft;
      let ft = ztm ft in
      let c = conv_or_error g pc f.loc "« conv » annonce" ft goal in
      let pq = prove g pc ft q in
      c pq
  | PName (x, None, None, None) when find_hyp pc x <> None ->
      let (i, h) = Option.get (find_hyp pc x) in
      if tm_eq h goal then K.Pax i
      else
        let c = conv_or_error g pc loc (Printf.sprintf "l'hypothèse « %s » prouve" x) h goal in
        c (K.Pax i)
  | PName (x, tys, insts, brs) ->
      if find_hyp pc x <> None then
        Loc.error loc "« %s » est une hypothèse : pas d'instances ni de sous-preuves" x;
      let r =
        match find_rule g x with
        | Some r -> r
        | None -> Loc.error loc "règle, théorème ou hypothèse inconnu « %s »" x in
      let ps = rule_sorts g loc r tys in
      List.iter (fun gd -> g.g_st.gchecks <- (loc, x, gd, ps) :: g.g_st.gchecks) r.r_guards;
      let ctxs = List.map (spc_of_sspec ps) r.r_ctx in
      List.iter (use_spc g.g_st loc) ctxs;
      let brs = Option.value brs ~default:[] in
      let np = List.length r.r_prems in
      if List.length brs <> np then
        Loc.error loc "« %s » attend %d sous-preuve(s), %d donnée(s)" x np (List.length brs);
      let mv = inst_vector g pc loc r ctxs insts in
      let v = List.map snd mv in
      let (concl, prems) = instantiate g (List.length pc.vars) r ps ctxs v in
      let pp = ref [] in
      let unknowns () = List.exists (fun (id, _) ->
          match id with Some id -> (Hashtbl.find metas id).msol = None | None -> false) mv in
      (* 1. la conclusion contre le but *)
      let conv_needed =
        match unify pp concl goal; resolve pp with
        | () -> false
        | exception (Fail | Postpone) ->
            (* si les instances sont toutes connues, on tente la conversion *)
            pp := [];
            if unknowns () then
              Loc.error loc "la conclusion de « %s », « %s », ne s'unifie pas avec le but « %s »"
                x (showp g pc concl) (showp g pc goal)
            else true in
      (* 2. les prémisses dont la sous-preuve donne sa formule *)
      if unknowns () then
        List.iter2 (fun (ext, _, pg) (b : branch) ->
            if unknowns () && ext = [] && b.bnames = [] && has_meta (ztm pg) then
              match synth g pc b.bproof with
              | Some f ->
                  (match unify pp pg f; resolve pp with
                   | () -> ()
                   | exception (Fail | Postpone) ->
                       Loc.error b.bproof.ploc "cette sous-preuve prouve « %s », mais « %s » attend « %s »"
                         (showp g pc f) x (showp g pc pg))
              | None -> ())
          prems brs;
      List.iter (fun (id, _) ->
          match id with
          | Some id ->
              let m = Hashtbl.find metas id in
              if m.msol = None then
                Loc.error m.mloc "impossible d'inférer %s : la donner explicitement" m.mdesc
          | None -> ()) mv;
      (match resolve pp with
       | () -> ()
       | exception (Fail | Postpone) -> pp := [ (S (ITop, []), S (IBot, [])) ]);
      if !pp <> [] then
        Loc.error loc "les instances de « %s » ne satisfont pas toutes les contraintes" x;
      let v = List.map zarg v in
      let concl = ztm concl in
      let kv = try to_kargs loc v with Unsolved -> Loc.error loc "instance non déterminée" in
      List.iter2 (fun (sp : spc) (A (_, u)) -> scan g loc (sp.dom @ specs pc) u) ctxs v;
      (* 3. les sous-preuves *)
      let subs = List.map2 (fun (ext, hyps, pg) (b : branch) ->
          let ext_n = List.length ext and hn = List.length hyps in
          let bn = List.map snd b.bnames in
          if List.length bn > ext_n + hn then
            Loc.error b.bproof.ploc "%d nom(s) donné(s), la prémisse lie %d variable(s) et %d hypothèse(s)"
              (List.length bn) ext_n hn;
          let nth_name i = match List.nth_opt bn i with Some x -> Some x | None -> None in
          let evars = List.mapi (fun i sp ->
              ((match nth_name i with Some x -> x | None -> "_"), sp)) ext in
          List.iter (use_spc g.g_st loc) ext;
          let ehyps = List.mapi (fun j h -> (nth_name (ext_n + j), ztm h)) hyps in
          let old = List.map (fun (n, h) -> (n, rename (fun i -> i + ext_n) h)) pc.hyps in
          let pc' = { vars = evars @ pc.vars; hyps = ehyps @ old } in
          List.iter (fun (_, h) -> scan g loc (specs pc') h) ehyps;
          prove g pc' (ztm pg) b.bproof) prems brs in
      let kps = List.fold_right (fun q acc -> K.Pcons (q, acc)) subs K.Pnil in
      let rn = (x, if r.r_loc <> None then [] else List.map (to_sexp loc) (Array.to_list ps)) in
      let pr = K.Prule (rn, kv, kps) in
      if not conv_needed && tm_eq concl goal then pr
      else
        let c = conv_or_error g pc loc (Printf.sprintf "« %s » prouve" x) concl goal in
        c pr

(* La formule prouvée par une sous-preuve, quand elle se lit sans but. *)
and synth g pc (p : proof) : tm option =
  match p.p with
  | PName (x, None, None, None) when find_hyp pc x <> None -> Some (snd (Option.get (find_hyp pc x)))
  | PName (x, tys, insts, _) ->
      (match find_rule g x with
       | None -> None
       | Some r ->
           let all_given = match insts with
             | None -> r.r_ctx = []
             | Some l -> List.for_all (function IArg _ -> true | IWild _ -> false) l in
           if not all_given then None
           else begin
             let ps = rule_sorts g p.ploc r tys in
             let ctxs = List.map (spc_of_sspec ps) r.r_ctx in
             let mv = inst_vector g pc p.ploc r ctxs insts in
             let (concl, _) = instantiate g (List.length pc.vars) r ps ctxs (List.map snd mv) in
             Some (ztm concl)
           end)
  | PConv _ -> None

(* ---------- Un théorème ---------- *)

type result = {
  pr_proof : kproof;
  pr_order : int * int;      (* ordre minimal de la preuve *)
}

let prove_theorem env rules cv (t : thm) : result =
  let st = new_st env t.th_pnames in
  let ps = Array.init (List.length t.th_pnames) (fun i -> Par i) in
  let ctx = List.map (spc_of_sspec ps) t.th_ctx in
  let locals = Hashtbl.create 8 in
  List.iter (fun lp ->
      Hashtbl.replace locals (fst lp) (rinfo_of_local ps (List.length ctx) lp)) t.th_lprems;
  let g = { g_env = env; g_st = st; g_rules = rules; g_cv = cv; g_pnames = t.th_pnames;
            g_locals = locals; g_theta = ctx } in
  let vars = List.combine t.th_ctxnames ctx in
  let hyps = List.map2 (fun n h -> (Some n, of_k env ctx ps h)) t.th_hypnames t.th_hyps in
  let goal = of_k env ctx ps t.th_concl in
  let pr = prove g { vars; hyps } goal t.th_proof in
  let ord = finish st in
  { pr_proof = pr; pr_order = ord }

(* Taille d'une preuve du noyau (nombre de nœuds de preuve). *)
let rec size (p : kproof) =
  match p with
  | K.Pax _ -> 1
  | K.Pconv (_, _, q) -> 1 + size q
  | K.Prule (_, _, qs) ->
      let rec go = function K.Pnil -> 0 | K.Pcons (q, r) -> size q + go r in
      1 + go qs

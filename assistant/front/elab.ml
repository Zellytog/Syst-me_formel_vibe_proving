(* Élaboration : résolution des noms, inférence des sortes, désucrage vers
   les termes bruts du noyau (indices de de Bruijn), contrôle de l'ordre
   (n,p) et calcul de l'ordre minimal. *)

open Ast
open Sorts
module K = Sfkernel.Kernel

(* ---------- Termes intermédiaires (sortes encore à résoudre) ---------- *)

type isym =
  | IConst of string * sty list
  | ILam of sty * sty
  | IApp of sty * sty
  | IImp | IAnd | IOr | ITop | IBot
  | IAll of sty
  | IEx of sty
  | IEq of sty

type iterm = IVar of int * iterm list | ISym of isym * iterm list

let rec to_rtm loc (t : iterm) : K.tsym K.rtm =
  match t with
  | IVar (i, a) -> K.Rvar (i, to_rargs loc a)
  | ISym (s, a) -> K.Rsym (to_tsym loc s, to_rargs loc a)

and to_rargs loc = function
  | [] -> K.Rnil
  | x :: r -> K.Rcons (to_rtm loc x, to_rargs loc r)

and to_tsym loc s : K.tsym =
  let e = to_sexp loc in
  match s with
  | IConst (c, ps) -> K.TConst (c, List.map e ps)
  | ILam (a, b) -> K.TLam (e a, e b)
  | IApp (a, b) -> K.TApp (e a, e b)
  | IImp -> K.TImp | IAnd -> K.TAnd | IOr -> K.TOr | ITop -> K.TTop | IBot -> K.TBot
  | IAll s -> K.TAll (e s)
  | IEx s -> K.TEx (e s)
  | IEq s -> K.TEq (e s)

(* η-expansé de la variable d'indice i, de spécification sp. *)
let rec eta i sp =
  let k = List.length sp.dom in
  IVar (i + k, List.mapi (fun j sj -> eta j sj) sp.dom)

(* ---------- Environnement ---------- *)

type origin = string   (* le fichier (nom déclaré) qui définit l'objet *)

type symdecl = {
  sdecl : K.sdecl;
  spnames : string list;
  sorigin : origin;
  sloc : Loc.t;
  is_def : bool;
}

type order = K.bound * K.bound

type env = {
  sorts : (string, origin * Loc.t) Hashtbl.t;
  syms : (string, symdecl) Hashtbl.t;
  convs : (string, origin * Loc.t) Hashtbl.t;
  rules : (string, origin * Loc.t) Hashtbl.t;
  order : order option;
}

let empty_env () = {
  sorts = Hashtbl.create 16; syms = Hashtbl.create 64;
  convs = Hashtbl.create 64; rules = Hashtbl.create 64; order = None }

let copy_env e = {
  sorts = Hashtbl.copy e.sorts; syms = Hashtbl.copy e.syms;
  convs = Hashtbl.copy e.convs; rules = Hashtbl.copy e.rules; order = e.order }

let where_ (o, l) =
  if l = Loc.dummy then Printf.sprintf "(%s)" o
  else Printf.sprintf "(voir %s)" (Loc.to_string l)

let add_unique tbl what (l, x) v =
  match Hashtbl.find_opt tbl x with
  | Some prev -> Loc.error l "%s « %s » existe déjà %s" what x (where_ prev)
  | None -> Hashtbl.replace tbl x v

let add_sym env (l, x) d =
  match Hashtbl.find_opt env.syms x with
  | Some prev -> Loc.error l "symbole « %s » existe déjà %s" x (where_ (prev.sorigin, prev.sloc))
  | None -> Hashtbl.replace env.syms x d

(* ---------- État d'élaboration d'une déclaration ---------- *)

type usage = Use | Quant

type st = {
  env : env;
  pnames : string list;                                  (* paramètres de sorte *)
  mutable uses : (Loc.t * sty * usage) list;
  mutable gchecks : (Loc.t * string * K.guard * sty array) list;
}

let new_st env pnames = { env; pnames; uses = []; gchecks = [] }

let use st loc s = st.uses <- (loc, s, Use) :: st.uses
let quant st loc s = st.uses <- (loc, s, Quant) :: st.uses
let use_spc st loc sp = List.iter (use st loc) (spc_sorts sp)

let show_s st s = Sorts.show st.pnames (zonk s)

let rec elab_ty st (t : ty) : sty =
  match t.ty with
  | TyArr (a, b) -> Arr (elab_ty st a, elab_ty st b)
  | TyName "O" -> O
  | TyName x ->
      let rec idx i = function
        | [] -> None
        | y :: r -> if x = y then Some i else idx (i + 1) r in
      (match idx 0 st.pnames with
       | Some i -> Par i
       | None ->
           if Hashtbl.mem st.env.sorts x then Base x
           else Loc.error t.tyloc "sorte inconnue « %s »" x)

let rec elab_spec st (s : spec) : spc =
  { dom = List.map (elab_spec st) s.sargs; cod = elab_ty st s.sres }

let elab_guard st = function
  | GData t -> K.GData (to_sexp t.tyloc (elab_ty st t))
  | GQuant t -> K.GQuant (to_sexp t.tyloc (elab_ty st t))

(* ---------- Termes ---------- *)

type ctx = (string * spc) list     (* la position est l'indice de de Bruijn *)

let lookup (ctx : ctx) x =
  let rec go i = function
    | [] -> None
    | (y, sp) :: r -> if x = y then Some (i, sp) else go (i + 1) r in
  go 0 ctx

let rec infer st (ctx : ctx) (t : term) : iterm * sty =
  let l = t.loc in
  match t.t with
  | Var (x, tys, args) ->
      (match lookup ctx x with
       | Some (i, sp) ->
           if tys <> None then Loc.error l "« %s » est une variable : pas de paramètres de sorte" x;
           let args = Option.value args ~default:[] in
           (IVar (i, check_args st ctx l x sp.dom args), sp.cod)
       | None ->
           match Hashtbl.find_opt st.env.syms x with
           | None -> Loc.error l "nom inconnu « %s »" x
           | Some d ->
               let np = d.sdecl.K.sd_arity in
               let ps =
                 match tys with
                 | Some ts ->
                     if List.length ts <> np then
                       Loc.error l "« %s » attend %d paramètre(s) de sorte, %d donné(s)" x np (List.length ts);
                     Array.of_list (List.map (elab_ty st) ts)
                 | None -> Array.init np (fun _ -> fresh ()) in
               let sp = spc_of_sspec ps d.sdecl.K.sd_spec in
               use_spc st l sp;
               List.iter (fun g -> st.gchecks <- (l, x, g, ps) :: st.gchecks) d.sdecl.K.sd_guards;
               let args = Option.value args ~default:[] in
               (ISym (IConst (x, Array.to_list ps), check_args st ctx l x sp.dom args), sp.cod))
  | Fun ((_, x), a, body) ->
      let a = elab_ty st a in
      let (bi, b) = infer st ((x, iota a) :: ctx) body in
      use st l a; use st l b; use st l (Arr (a, b));
      (ISym (ILam (a, b), [bi]), Arr (a, b))
  | App (f, u) ->
      let (fi, fs) = infer st ctx f in
      let a = fresh () and b = fresh () in
      (try unify fs (Arr (a, b))
       with Mismatch -> Loc.error f.loc "fonction attendue, terme de sorte %s" (show_s st fs));
      let ui = check st ctx u a in
      use st l (Arr (a, b));
      (ISym (IApp (a, b), [fi; ui]), b)
  | Top -> (ISym (ITop, []), O)
  | Bot -> (ISym (IBot, []), O)
  | Imp (a, b) -> (ISym (IImp, [form st ctx a; form st ctx b]), O)
  | And (a, b) -> (ISym (IAnd, [form st ctx a; form st ctx b]), O)
  | Or (a, b) -> (ISym (IOr, [form st ctx a; form st ctx b]), O)
  | Not a -> (ISym (IImp, [form st ctx a; ISym (IBot, [])]), O)
  | Iff (a, b) ->
      let a = form st ctx a and b = form st ctx b in
      (ISym (IAnd, [ISym (IImp, [a; b]); ISym (IImp, [b; a])]), O)
  | All ((_, x), a, body) ->
      let a = elab_ty st a in
      use st l a; quant st l a;
      (ISym (IAll a, [form st ((x, iota a) :: ctx) body]), O)
  | Ex ((_, x), a, body) ->
      let a = elab_ty st a in
      use st l a; quant st l a;
      (ISym (IEx a, [form st ((x, iota a) :: ctx) body]), O)
  | Eq (a, b) ->
      let (ai, s) = infer st ctx a in
      let bi = check st ctx b s in
      use st l s; quant st l s;
      (ISym (IEq s, [ai; bi]), O)

and check st ctx t s =
  let (ti, s') = infer st ctx t in
  unify_at t.loc st.pnames s s';
  ti

and form st ctx t = use st t.loc O; check st ctx t O

and check_args st ctx l x dom args =
  let k = List.length dom and m = List.length args in
  if k <> m then Loc.error l "« %s » attend %d argument(s), %d donné(s)" x k m;
  List.map2 (check_arg st ctx) dom args

and check_arg st ctx sp (a : arg) =
  let k = List.length sp.dom and m = List.length a.binders in
  if k <> m then begin
    if m = 0 then Loc.error a.body.loc "argument sous %d lieur(s) attendu (« x₁ … xₖ. t »)" k
    else Loc.error a.body.loc "%d lieur(s) attendu(s), %d donné(s)" k m
  end;
  let ctx' = List.map2 (fun (_, x) s -> (x, s)) a.binders sp.dom @ ctx in
  check st ctx' a.body sp.cod

(* ---------- Fin d'une déclaration : sortes résolues, ordre ---------- *)

(* Vérifie les sortes utilisées et rend l'ordre minimal des parties
   concrètes (None si rien de concret, ce qui n'arrive pas pour un énoncé). *)
let finish st : (int * int) =
  let nmin = ref 0 and pmin = ref 0 in
  let record s u =
    let (m, q) = grade s in
    let (m, q) = match u with Use -> (m, q) | Quant -> (m + 1, q + 1) in
    nmin := max !nmin m; pmin := max !pmin q in
  let check_one (l, s, u) =
    let s = zonk s in
    (match s with
     | _ when not (concrete s) ->
         let rec has_meta s = match repr s with
           | Meta _ -> true | Arr (a, b) -> has_meta a || has_meta b | _ -> false in
         if has_meta s then Loc.error l "sorte non déterminée (préciser les paramètres de sorte {…})"
     | _ ->
         record s u;
         match st.env.order with
         | None -> ()
         | Some o ->
             (match u with
              | Use ->
                  if not (exists_at o s) then
                    Loc.error l "la sorte %s, de grade %s, n'existe pas à l'ordre %s"
                      (show_s st s) (show_grade (grade s)) (show_order o)
              | Quant ->
                  if not (quantifiable_at o s) then
                    Loc.error l "la sorte %s, de grade %s, n'est pas quantifiable à l'ordre %s"
                      (show_s st s) (show_grade (grade s)) (show_order o)))
  in
  List.iter check_one (List.rev st.uses);
  List.iter
    (fun (l, x, g, ps) ->
       match g with
       | K.GData e ->
           let s = zonk (of_sexp ps e) in
           if concrete s && snd (grade s) <> 0 then
             Loc.error l "« %s » : la garde « data %s » n'est pas satisfaite" x (show_s st s)
       | K.GQuant e ->
           let s = zonk (of_sexp ps e) in
           if concrete s then check_one (l, s, Quant))
    (List.rev st.gchecks);
  (!nmin, !pmin)

let rtm st loc it = ignore st; to_rtm loc it

(* ---------- Déclarations ---------- *)

let params_names ps = List.map snd ps

let check_params (ps : name list) =
  let rec go seen = function
    | [] -> ()
    | (l, x) :: r -> if List.mem x seen then Loc.error l "paramètre « %s » répété" x; go (x :: seen) r
  in go [] ps

let binders_ctx st (bs : binder list) : ctx =
  List.map (fun ((l, x), sp) -> let s = elab_spec st sp in use_spc st l s; (x, s)) bs

let sspecs loc (ctx : ctx) = List.map (fun (_, sp) -> sspec_of_spc loc sp) ctx

(* sort N *)
let elab_sort env origin (l, x) =
  if x = "O" then Loc.error l "« O » est la sorte des propositions";
  add_unique env.sorts "sorte" (l, x) (origin, l)

(* symbol c{ps} : spec where g *)
let elab_symbol env origin ~name ~params ~spec ~guards =
  check_params params;
  let st = new_st env (params_names params) in
  let sp = elab_spec st spec in
  let gs = List.map (elab_guard st) guards in
  let d = { K.sd_name = snd name; sd_arity = List.length params; sd_guards = gs;
            sd_spec = sspec_of_spc (fst name) sp } in
  add_sym env name { sdecl = d; spnames = params_names params;
                                       sorigin = origin; sloc = fst name; is_def = false };
  d

(* conv c{ps} (x : σ)… : l ~> r where g *)
let elab_conv env origin ~name ~params ~mvars ~lhs ~rhs ~guards =
  check_params params;
  let st = new_st env (params_names params) in
  let ctx = binders_ctx st mvars in
  let (li, s) = infer st ctx lhs in
  let ri = check st ctx rhs s in
  ignore (finish st);
  let gs = List.map (elab_guard st) guards in
  add_unique env.convs "conversion" name (origin, fst name);
  { K.ct_name = snd name; ct_arity = List.length params; ct_guards = gs;
    ct_ctx = sspecs (fst name) ctx; ct_lhs = to_rtm lhs.loc li; ct_rhs = to_rtm rhs.loc ri }

(* def c{ps} (x : σ)… : τ := t where g : un symbole et sa conversion δ. *)
type def_out = { d_sym : K.sdecl; d_delta : K.ctemplate; d_order : int * int }

let elab_def env origin ~name ~params ~args ~ty ~body ~guards =
  check_params params;
  let st = new_st env (params_names params) in
  let ctx = binders_ctx st args in
  let t = elab_ty st ty in
  use st (fst name) t;
  let bi = check st ctx body t in
  let ord = finish st in
  let gs = List.map (elab_guard st) guards in
  let l = fst name in
  let np = List.length params in
  let sd = { K.sd_name = snd name; sd_arity = np; sd_guards = gs;
             sd_spec = K.SSpec (sspecs l ctx, to_sexp l t) } in
  let lhs = ISym (IConst (snd name, List.init np (fun i -> Par i)),
                  List.mapi (fun i (_, sp) -> eta i sp) ctx) in
  add_sym env name { sdecl = sd; spnames = params_names params;
                                       sorigin = origin; sloc = l; is_def = true };
  add_unique env.convs "conversion" name (origin, l);
  { d_sym = sd;
    d_delta = { K.ct_name = snd name; ct_arity = np; ct_guards = gs; ct_ctx = sspecs l ctx;
                ct_lhs = to_rtm l lhs; ct_rhs = to_rtm body.loc bi };
    d_order = ord }

(* axiom et rule : des gabarits de règles. *)
let elab_rule env origin ~name ~params ~mvars ~prems ~concl ~guards =
  check_params params;
  let st = new_st env (params_names params) in
  let ctx = binders_ctx st mvars in
  let prem (p : premise) =
    let ext = List.map (fun ((l, x), t) -> let s = elab_ty st t in use st l s; (x, iota s)) p.pext in
    let ctx' = ext @ ctx in
    let hs = List.map (fun h -> (h, form st ctx' h)) p.phyps in
    let g = form st ctx' p.pgoal in
    (ext, hs, (p.pgoal, g)) in
  let ps = List.map prem prems in
  let c = form st ctx concl in
  let ord = finish st in
  let gs = List.map (elab_guard st) guards in
  let l = fst name in
  add_unique env.rules "règle" name (origin, l);
  let tp (ext, hs, (gt, g)) =
    { K.tp_ext = sspecs l ext;
      tp_hyps = List.map (fun (h, i) -> to_rtm h.loc i) hs;
      tp_goal = to_rtm gt.loc g } in
  ({ K.rt_name = snd name; rt_arity = List.length params; rt_guards = gs;
     rt_ctx = sspecs l ctx; rt_prems = List.map tp ps; rt_concl = to_rtm concl.loc c },
   ord)

(* theorem : un énoncé ; la preuve est élaborée en phase 6. *)
type thm = {
  th_name : string;
  th_loc : Loc.t;
  th_origin : origin;
  th_pnames : string list;
  th_guards : K.guard list;
  th_ctx : K.sspec list;          (* métavariables puis variables de contexte *)
  th_ctxnames : string list;
  th_hyps : K.tsym K.rtm list;
  th_hypnames : string list;
  th_lprems : (string * K.tpremise) list;   (* prémisses locales (règle dérivée) *)
  th_concl : K.tsym K.rtm;
  th_proof : proof;
  th_order : int * int;           (* ordre minimal de l'énoncé *)
  th_stmt : hyp list * term;      (* pour l'affichage *)
  th_ctxsurf : (name * ty) list;
  th_mvsurf : binder list;
}

let default_hyp_name i = if i = 0 then "h" else "h" ^ string_of_int (i + 1)

let elab_theorem ?(lprems = []) env origin ~name ~params ~mvars ~ctxv ~hyps ~concl ~proof ~guards =
  check_params params;
  let st = new_st env (params_names params) in
  let ctx = binders_ctx st mvars in
  let cv = List.map (fun ((l, x), t) -> let s = elab_ty st t in use st l s; (x, iota s)) ctxv in
  (* les métavariables d'abord (indices 0, 1, …), puis le contexte *)
  let ctx = ctx @ cv in
  let hs = List.map (fun (_, h) -> (h, form st ctx h)) hyps in
  let lps = List.map (fun (x, (p : premise)) ->
      let ext = List.map (fun ((l, x), t) -> let s = elab_ty st t in use st l s; (x, iota s)) p.pext in
      let ctx' = ext @ ctx in
      let hs = List.map (fun h -> (h, form st ctx' h)) p.phyps in
      let g = form st ctx' p.pgoal in
      (x, ext, hs, (p.pgoal, g))) lprems in
  let c = form st ctx concl in
  let ord = finish st in
  let gs = List.map (elab_guard st) guards in
  let l = fst name in
  add_unique env.rules "règle" name (origin, l);
  let lps = List.map (fun (x, ext, hs, (gt, g)) ->
      (x, { K.tp_ext = sspecs l ext;
            tp_hyps = List.map (fun (h, i) -> to_rtm h.loc i) hs;
            tp_goal = to_rtm gt.loc g })) lps in
  let rec dupl = function
    | [] -> ()
    | x :: r -> if List.mem x r then Loc.error l "prémisse « %s » nommée deux fois" x; dupl r in
  dupl (List.map fst lps);
  let hnames = List.mapi (fun i (n, _) -> match n with Some (_, x) -> x | None -> default_hyp_name i) hyps in
  let rec dup = function
    | [] -> ()
    | x :: r -> if List.mem x r then Loc.error l "hypothèse « %s » nommée deux fois" x; dup r in
  dup hnames;
  { th_name = snd name; th_loc = l; th_origin = origin; th_pnames = params_names params;
    th_guards = gs; th_ctx = sspecs l ctx; th_ctxnames = List.map fst ctx;
    th_hyps = List.map (fun (h, i) -> to_rtm h.loc i) hs; th_hypnames = hnames;
    th_lprems = lps; th_concl = to_rtm concl.loc c; th_proof = proof; th_order = ord;
    th_stmt = (hyps, concl); th_ctxsurf = ctxv; th_mvsurf = mvars }

(* ---------- Noms libres (pour l'ordre des déclarations, D9) ---------- *)

let rec free_term bound acc (t : term) =
  match t.t with
  | Var (x, _, args) ->
      let acc = if List.mem x bound then acc else x :: acc in
      List.fold_left (free_arg bound) acc (Option.value args ~default:[])
  | Fun ((_, x), _, b) | All ((_, x), _, b) | Ex ((_, x), _, b) -> free_term (x :: bound) acc b
  | App (a, b) | Imp (a, b) | And (a, b) | Or (a, b) | Iff (a, b) | Eq (a, b) ->
      free_term bound (free_term bound acc a) b
  | Not a -> free_term bound acc a
  | Top | Bot -> acc

and free_arg bound acc (a : arg) = free_term (List.map snd a.binders @ bound) acc a.body

(* Noms de règles utilisés dans une preuve. *)
let rec rules_of_proof bound acc (p : proof) =
  match p.p with
  | PConv (_, q) -> rules_of_proof bound acc q
  | PName (x, _, _, brs) ->
      let acc = if List.mem x bound then acc else x :: acc in
      List.fold_left
        (fun acc b -> rules_of_proof (List.map snd b.bnames @ bound) acc b.bproof)
        acc (Option.value brs ~default:[])

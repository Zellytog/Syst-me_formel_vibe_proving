(* Un projet : un ensemble de fichiers .sig, .theory, .formal. Chargement,
   graphe des dépendances entre fichiers (extends, on, uses) et dans un
   fichier (définitions et théorèmes, dans n'importe quel ordre : D9),
   élaboration dans l'ordre, et confrontation avec le noyau extrait. *)

open Ast
open Elab
module K = Sfkernel.Kernel

type sig_info = {
  si_name : string;
  si_path : string;
  si_anc : string list;               (* les signatures incluses, elle comprise *)
  si_sorts : string list;             (* toutes, héritées comprises *)
  si_syms : symdecl list;
  si_convs : K.ctemplate list;
  si_env : env;
  si_own : int * int * int;           (* sortes, symboles, conversions propres *)
}

type item =
  | IDef of string * def_out
  | IRule of string * bool * K.rtemplate * (int * int)    (* axiome ? *)

type theory_info = {
  ti_name : string;
  ti_path : string;
  ti_sig : sig_info;
  ti_anc : string list;               (* théories incluses, elle comprise *)
  ti_order : order;
  ti_classical : bool;
  ti_defs : symdecl list;             (* définitions de la théorie, héritées comprises *)
  ti_deltas : K.ctemplate list;
  ti_rules : K.rtemplate list;        (* axiomes et règles, sans le prélude *)
  ti_env : env;
  ti_items : item list;               (* propres, dans l'ordre d'élaboration *)
}

type formal_info = {
  fi_name : string;
  fi_path : string;
  fi_theory : theory_info;
  fi_defs : symdecl list;             (* définitions des formal utilisés et propres *)
  fi_deltas : K.ctemplate list;
  fi_thms : thm list;                 (* théorèmes des formal utilisés et propres *)
  fi_own_defs : (string * def_out) list;
  fi_own_thms : thm list;
  fi_env : env;
  fi_dentries : (string * K.dentry) list;   (* tous les théorèmes, du plus ancien au plus récent *)
  fi_proofs : (string * proof_report) list; (* les théorèmes propres *)
  fi_mods : Proof.modconv list;       (* conversions modulo : des formal utilisés, puis propres *)
  fi_own_mods : string list;          (* noms des conversions modulo propres *)
}

and proof_report = {
  pf_order : int * int;          (* ordre minimal : énoncé et preuve *)
  pf_checked : bool;             (* vérifié une fois pour toutes (sans paramètre de sorte) *)
  pf_size : int;                 (* nombre de nœuds de la preuve du noyau *)
}

(* Un fichier translate T₁ → T₂ (traduction identité, I2′) : un formal sur
   T₂ dont les théorèmes propres comprennent les obligations (les règles de
   T₁ absentes de T₂, prouvées dans T₂), suivi des théorèmes des formal
   transportés, revérifiés dans T₂. *)
type translate_info = {
  tr_fi : formal_info;               (* vu comme un formal sur T₂ *)
  tr_from : theory_info;
  tr_transported : string list;      (* les formal transportés *)
  tr_entries : (string * K.dentry) list;   (* les entrées transportées *)
  tr_obligations : string list;      (* les règles de T₁ prouvées ici *)
  tr_added : symdecl list;           (* définitions de T₁ ajoutées à T₂ *)
}

type info =
  | ISig of sig_info | ITheory of theory_info | IFormal of formal_info
  | ITranslate of translate_info

type project = {
  files : file list;
  infos : (string, info) Hashtbl.t;
  order_ : string list;               (* ordre d'élaboration des fichiers *)
}

exception Kernel_disagrees of Loc.t * string

(* ---------- Tables complètes pour le noyau ---------- *)

let prelude classical = if classical then K.classical_prelude else K.intuitionistic_prelude

let theory_tables (ti : theory_info) =
  let tbl = List.map (fun d -> d.sdecl) (ti.ti_sig.si_syms @ ti.ti_defs) in
  let ct = K.conv_prelude @ ti.ti_sig.si_convs @ ti.ti_deltas in
  let rt = prelude ti.ti_classical @ ti.ti_rules in
  (tbl, ct, rt)

let formal_tables (fi : formal_info) =
  let (tbl, ct, rt) = theory_tables fi.fi_theory in
  (tbl @ List.map (fun d -> d.sdecl) fi.fi_defs, ct @ fi.fi_deltas, rt)

(* ---------- Tri topologique ---------- *)

(* nodes : (clé, loc, dépendances) ; rend les clés dans un ordre compatible. *)
let topo (what : string) (nodes : (string * Loc.t * string list) list) : string list =
  let tbl = Hashtbl.create 16 in
  List.iter (fun (k, l, d) -> Hashtbl.replace tbl k (l, d)) nodes;
  let state = Hashtbl.create 16 in
  let out = ref [] in
  let rec visit path k =
    match Hashtbl.find_opt state k with
    | Some `Done -> ()
    | Some `Active ->
        (* path : le plus récent en tête ; le cycle va de k à k *)
        let rec upto = function [] -> [] | x :: r -> if x = k then [x] else x :: upto r in
        let cyc = List.rev (upto path) @ [k] in
        let (l, _) = Hashtbl.find tbl k in
        Loc.error l "cycle de %s : %s" what (String.concat " -> " cyc)
    | None ->
        Hashtbl.replace state k `Active;
        let (_, deps) = Hashtbl.find tbl k in
        List.iter (fun d -> if Hashtbl.mem tbl d then visit (k :: path) d) deps;
        Hashtbl.replace state k `Done;
        out := k :: !out
  in
  List.iter (fun (k, _, _) -> visit [] k) nodes;
  List.rev !out

(* ---------- Fusion des environnements hérités ---------- *)

let merge_into (dst : env) (src : env) =
  let merge what tbl stbl getorigin =
    Hashtbl.iter
      (fun x v ->
         match Hashtbl.find_opt tbl x with
         | None -> Hashtbl.replace tbl x v
         | Some v' ->
             let (o, l) = getorigin v and (o', _) = getorigin v' in
             if o <> o' then Loc.error l "%s « %s » défini à la fois dans %s et dans %s" what x o o')
      stbl in
  merge "sorte" dst.sorts src.sorts (fun v -> v);
  merge "symbole" dst.syms src.syms (fun d -> (d.sorigin, d.sloc));
  merge "conversion" dst.convs src.convs (fun v -> v);
  merge "règle" dst.rules src.rules (fun v -> v)

(* listes sans doublons, dans l'ordre *)
let union key l1 l2 =
  l1 @ List.filter (fun x -> not (List.exists (fun y -> key y = key x) l1)) l2

let prelude_env classical =
  let e = empty_env () in
  List.iter (fun r -> Hashtbl.replace e.rules r.K.rt_name ("prélude", Loc.dummy)) (prelude classical);
  List.iter (fun c -> Hashtbl.replace e.convs c.K.ct_name ("prélude", Loc.dummy)) K.conv_prelude;
  e

(* Les règles de congruence pour ⇔ aux positions logiques, ajoutées au
   premier formal qui déclare des conversions modulo : chaque pas modulo
   est compilé en applications de ces règles (règles dérivées à prémisses
   locales : step prouve la cible du sous-terme à partir de sa source). *)
let cong_source = {|formal Cong on Logic
rule cong_and_l (A A' B : O) : step : A' |- A ; src : |- A' /\ B ==> A /\ B
proof and_I[A, B](step(and_E1[A', B](src)), and_E2[A', B](src)) qed
rule cong_and_r (A B B' : O) : step : B' |- B ; src : |- A /\ B' ==> A /\ B
proof and_I[A, B](and_E1[A, B'](src), step(and_E2[A, B'](src))) qed
rule cong_or_l (A A' B : O) : step : A' |- A ; src : |- A' \/ B ==> A \/ B
proof or_E[A', B, A \/ B](src, \a. or_I1[A, B](step(a)), \b. or_I2[A, B](b)) qed
rule cong_or_r (A B B' : O) : step : B' |- B ; src : |- A \/ B' ==> A \/ B
proof or_E[A, B', A \/ B](src, \a. or_I1[A, B](a), \b. or_I2[A, B](step(b))) qed
rule cong_imp_l (A A' B : O) : step : A |- A' ; src : |- A' -> B ==> A -> B
proof imp_I[A, B](\a. imp_E[A', B](src, step(a))) qed
rule cong_imp_r (A B B' : O) : step : B' |- B ; src : |- A -> B' ==> A -> B
proof imp_I[A, B](\a. step(imp_E[A, B'](src, a))) qed
rule cong_all{s} (P P' : [s] -> O) :
  step : [x : s] P'(x) |- P(x) ; src : |- forall x : s, P'(x) ==> forall x : s, P(x)
  where quant s
proof all_I{s}[x. P(x)](\x. step[x](all_E{s}[y. P'(y), x](src))) qed
rule cong_ex{s} (P P' : [s] -> O) :
  step : [x : s] P'(x) |- P(x) ; src : |- exists x : s, P'(x) ==> exists x : s, P(x)
  where quant s
proof ex_E{s}[y. P'(y), exists y : s, P(y)](src, \x h. ex_I{s}[y. P(y), x](step[x](h))) qed
|}

let cong_decls = lazy ((Parse.parse_file "(règles de congruence intégrées)" cong_source).decls)

(* ---------- Élaboration des fichiers ---------- *)

let get_sig infos (l, x) =
  match Hashtbl.find_opt infos x with
  | Some (ISig s) -> s
  | Some _ -> Loc.error l "« %s » n'est pas une signature" x
  | None -> Loc.error l "signature inconnue « %s »" x

let get_theory infos (l, x) =
  match Hashtbl.find_opt infos x with
  | Some (ITheory t) -> t
  | Some _ -> Loc.error l "« %s » n'est pas une théorie" x
  | None -> Loc.error l "théorie inconnue « %s »" x

let get_formal infos (l, x) =
  match Hashtbl.find_opt infos x with
  | Some (IFormal f) -> f
  | Some (ITranslate t) -> t.tr_fi
  | Some _ -> Loc.error l "« %s » n'est pas un fichier formal" x
  | None -> Loc.error l "fichier formal inconnu « %s »" x

let elab_sig infos (f : file) : sig_info =
  let name = snd f.fname in
  let origin = name in
  let parents = List.map (get_sig infos) f.parents in
  let env = empty_env () in
  List.iter (fun p -> merge_into env p.si_env) parents;
  let anc = List.fold_left (fun acc p -> union Fun.id acc p.si_anc) [] parents @ [name] in
  let sorts = List.fold_left (fun acc p -> union Fun.id acc p.si_sorts) [] parents in
  let syms = List.fold_left (fun acc p -> union (fun d -> d.sdecl.K.sd_name) acc p.si_syms) [] parents in
  let convs = List.fold_left (fun acc p -> union (fun c -> c.K.ct_name) acc p.si_convs) [] parents in
  (* le prélude occupe ses noms de conversions *)
  Hashtbl.iter (fun x v -> if not (Hashtbl.mem env.convs x) then Hashtbl.replace env.convs x v)
    (prelude_env false).convs;
  let own_sorts = ref [] and own_syms = ref [] and own_convs = ref [] in
  (* sortes, puis symboles, puis conversions : rien de récursif *)
  List.iter (function
      | DSort n -> elab_sort env origin n; own_sorts := snd n :: !own_sorts
      | DSymbol _ | DConv _ -> ()
      | d ->
          let l = match d with
            | DOrder (l, _, _) | DLogic (l, _) -> l
            | DDef { name; _ } | DTheorem { name; _ } -> fst name
            | DAxiom { name; _ } | DRule { name; _ } -> fst name
            | _ -> Loc.dummy in
          Loc.error l "déclaration interdite dans une signature (seulement sort, symbol, conv)")
    f.decls;
  List.iter (function
      | DSymbol { name = n; params; spec; guards } ->
          ignore (elab_symbol env origin ~name:n ~params ~spec ~guards);
          own_syms := Hashtbl.find env.syms (snd n) :: !own_syms
      | _ -> ()) f.decls;
  List.iter (function
      | DConv { name = n; params; mvars; lhs; rhs; guards; cproof } ->
          if cproof <> None then
            Loc.error (fst n) "conversion prouvée dans une signature (une conversion modulo se déclare dans un formal)";
          own_convs := elab_conv env origin ~name:n ~params ~mvars ~lhs ~rhs ~guards :: !own_convs
      | _ -> ()) f.decls;
  let own_sorts = List.rev !own_sorts and own_syms = List.rev !own_syms
  and own_convs = List.rev !own_convs in
  { si_name = name; si_path = f.path; si_anc = anc;
    si_sorts = sorts @ own_sorts; si_syms = syms @ own_syms; si_convs = convs @ own_convs;
    si_env = env;
    si_own = (List.length own_sorts, List.length own_syms, List.length own_convs) }

(* Les définitions d'un fichier, dans l'ordre de leurs dépendances. *)
let sort_defs decls : def_r list =
  let defs = List.filter_map (function
      | DDef (r : def_r) -> Some (snd r.name, (fst r.name, r))
      | _ -> None) decls in
  let names = List.map fst defs in
  let nodes = List.map (fun (x, (l, (r : def_r))) ->
      let deps = free_term (List.map snd (List.map fst r.args)) [] r.body in
      (x, l, List.filter (fun y -> List.mem y names) deps)) defs in
  List.map (fun x -> snd (List.assoc x defs)) (topo "définitions" nodes)

let elab_theory infos (f : file) : theory_info =
  let name = snd f.fname in
  let origin = name in
  let sg = get_sig infos (Option.get f.on_) in
  let parents = List.map (get_theory infos) f.parents in
  List.iter2
    (fun p (l, x) ->
       if not (List.mem p.ti_sig.si_name sg.si_anc) then
         Loc.error l "la théorie %s est sur %s, qui n'est pas incluse dans %s" x p.ti_sig.si_name sg.si_name)
    parents f.parents;
  (* ordre et logique : propres, sinon hérités *)
  let own_order = List.filter_map (function DOrder (l, n, p) -> Some (l, n, p) | _ -> None) f.decls in
  let own_logic = List.filter_map (function DLogic (l, c) -> Some (l, c) | _ -> None) f.decls in
  let kb = function BFin k -> K.Fin k | BOmega -> K.Omega in
  let order =
    match own_order, parents with
    | [(_, n, p)], _ -> (kb n, kb p)
    | (l, _, _) :: _ :: _, _ -> Loc.error l "ordre fixé deux fois"
    | [], p :: rest ->
        List.iter (fun q -> if q.ti_order <> p.ti_order then
                      Loc.error (fst f.fname) "ordres hérités différents : %s et %s"
                        (Sorts.show_order p.ti_order) (Sorts.show_order q.ti_order)) rest;
        p.ti_order
    | [], [] -> Loc.error (fst f.fname) "ordre non fixé (« order (n, p) »)" in
  (match order with
   | (_, K.Fin 0) -> Loc.error (fst f.fname) "p = 0 : la sorte O n'existerait pas"
   | _ -> ());
  let classical =
    match own_logic with
    | [(_, c)] -> c
    | (l, _) :: _ :: _ -> Loc.error l "logique fixée deux fois"
    | [] -> List.exists (fun p -> p.ti_classical) parents in
  let env = copy_env sg.si_env in
  let env = { env with order = Some order } in
  List.iter (fun p -> merge_into env { p.ti_env with order = None }) parents;
  merge_into env (prelude_env classical);
  let anc = List.fold_left (fun acc p -> union Fun.id acc p.ti_anc) [] parents @ [name] in
  let defs = List.fold_left (fun acc p -> union (fun d -> d.sdecl.K.sd_name) acc p.ti_defs) [] parents in
  let deltas = List.fold_left (fun acc p -> union (fun c -> c.K.ct_name) acc p.ti_deltas) [] parents in
  let rules = List.fold_left (fun acc p -> union (fun r -> r.K.rt_name) acc p.ti_rules) [] parents in
  List.iter (function
      | DSort (l, _) | DSymbol { name = (l, _); _ } | DConv { name = (l, _); _ } ->
          Loc.error l "déclaration de signature dans une théorie"
      | DTheorem ({ name = (l, _); _ } : theorem_r) -> Loc.error l "théorème dans une théorie (à mettre dans un formal)"
      | _ -> ()) f.decls;
  let items = ref [] in
  List.iter (fun (r : def_r) ->
      let d = elab_def env origin ~name:r.name ~params:r.params ~args:r.args ~ty:r.ty
          ~body:r.body ~guards:r.guards in
      items := IDef (snd r.name, d) :: !items)
    (sort_defs f.decls);
  List.iter (function
      | DAxiom { name = n; params; mvars; stmt; guards } ->
          let (r, o) = elab_rule env origin ~name:n ~params ~mvars ~prems:[] ~concl:stmt ~guards in
          items := IRule (snd n, true, r, o) :: !items
      | DRule { name = n; params; mvars; prems; concl; guards; rproof; _ } ->
          (match rproof with
           | Some p -> Loc.error p.ploc "règle prouvée dans une théorie (à mettre dans un formal)"
           | None -> ());
          let (r, o) = elab_rule env origin ~name:n ~params ~mvars ~prems ~concl ~guards in
          items := IRule (snd n, false, r, o) :: !items
      | _ -> ()) f.decls;
  let items = List.rev !items in
  let own_defs = List.filter_map (function IDef (x, _) -> Some (Hashtbl.find env.syms x) | _ -> None) items in
  let own_deltas = List.filter_map (function IDef (_, d) -> Some d.d_delta | _ -> None) items in
  let own_rules = List.filter_map (function IRule (_, _, r, _) -> Some r | _ -> None) items in
  { ti_name = name; ti_path = f.path; ti_sig = sg; ti_anc = anc; ti_order = order;
    ti_classical = classical; ti_defs = defs @ own_defs; ti_deltas = deltas @ own_deltas;
    ti_rules = rules @ own_rules; ti_env = env; ti_items = items }

let rec elab_formal infos (f : file) : formal_info =
  let th = get_theory infos (Option.get f.on_) in
  let used = List.map (get_formal infos) f.parents in
  List.iter2
    (fun u (l, x) ->
       if not (List.mem u.fi_theory.ti_name th.ti_anc) then
         Loc.error l "%s est sur la théorie %s, qui n'est pas incluse dans %s" x u.fi_theory.ti_name th.ti_name)
    used f.parents;
  elab_formal_in f th used

and elab_formal_in (f : file) th used : formal_info =
  let name = snd f.fname in
  let env = copy_env th.ti_env in
  List.iter (fun u ->
      (* seuls les ajouts du formal utilisé : ses définitions et théorèmes *)
      List.iter (fun d -> merge_into env
                     (let e = empty_env () in Hashtbl.replace e.syms d.sdecl.K.sd_name d;
                      Hashtbl.replace e.convs d.sdecl.K.sd_name (d.sorigin, d.sloc); e)) u.fi_defs;
      List.iter (fun t -> merge_into env
                     (let e = empty_env () in Hashtbl.replace e.rules t.th_name (t.th_origin, t.th_loc); e))
        u.fi_thms) used;
  let defs = List.fold_left (fun acc u -> union (fun d -> d.sdecl.K.sd_name) acc u.fi_defs) [] used in
  let deltas = List.fold_left (fun acc u -> union (fun c -> c.K.ct_name) acc u.fi_deltas) [] used in
  let thms = List.fold_left (fun acc u -> union (fun t -> t.th_name) acc u.fi_thms) [] used in
  List.iter (function
      | DSort (l, _) | DSymbol { name = (l, _); _ } | DConv { name = (l, _); cproof = None; _ } ->
          Loc.error l "déclaration de signature dans un fichier formal (une conversion modulo demande ses preuves : conv … proof π₁ ; π₂ qed)"
      | DAxiom { name = (l, _); _ } | DRule { name = (l, _); rproof = None; _ } ->
          Loc.error l "axiome ou règle non prouvée dans un fichier formal (à mettre dans une théorie)"
      | DOrder (l, _, _) | DLogic (l, _) -> Loc.error l "l'ordre et la logique sont fixés par la théorie"
      | _ -> ()) f.decls;
  let own_defs = List.map (fun (r : def_r) ->
      (snd r.name, elab_def env name ~name:r.name ~params:r.params ~args:r.args ~ty:r.ty
         ~body:r.body ~guards:r.guards)) (sort_defs f.decls) in
  (* théorèmes, dans l'ordre de leurs dépendances (règles utilisées) *)
  (* les conversions modulo propres : deux théorèmes chacune, et les règles
     de congruence (une fois par lignée de formal) *)
  let own_convs = List.filter_map (function
      | DConv { name; params; mvars; lhs; rhs; guards; cproof = Some (p1, p2) } ->
          Some (name, params, mvars, lhs, rhs, guards, p1, p2)
      | _ -> None) f.decls in
  let decls =
    if own_convs <> [] && not (Hashtbl.mem env.rules "cong_and_l") then f.decls @ Lazy.force cong_decls
    else f.decls in
  let conv_thms = List.concat_map (fun ((l, n), params, mvars, lhs, rhs, guards, p1, p2) ->
      let mk suffix h c pr : string * theorem_r =
        (n ^ suffix, { name = (l, n ^ suffix); params; mvars; ctx = []; hyps = [ (Some (l, "h"), h) ];
                       lprems = []; concl = c; proof = pr; guards }) in
      [ mk "_l2r" lhs rhs p1; mk "_r2l" rhs lhs p2 ]) own_convs in
  let ths = conv_thms @ List.filter_map (function
      | DTheorem (r : theorem_r) -> Some (snd r.name, r)
      | DRule { name; params; mvars; prems; pnames; concl; guards; rproof = Some proof } ->
          (* règle dérivée : toutes ses prémisses sont locales, nommées p1, p2, … par défaut *)
          let lprems = List.mapi (fun i (n, p) ->
              ((match n with Some (_, x) -> x | None -> "p" ^ string_of_int (i + 1)), p))
              (List.combine pnames prems) in
          Some (snd name, ({ name; params; mvars; ctx = []; hyps = []; lprems; concl; proof; guards }
                           : theorem_r))
      | _ -> None) decls in
  let names = List.map fst ths in
  let nodes = List.map (fun (x, (r : theorem_r)) ->
      let deps = rules_of_proof (List.map fst r.lprems) [] r.proof in
      (x, fst r.name, List.filter (fun y -> List.mem y names) deps)) ths in
  let own_thms = List.map (fun x ->
      let (r : theorem_r) = List.assoc x ths in
      elab_theorem env name ~name:r.name ~params:r.params ~mvars:r.mvars ~ctxv:r.ctx
        ~hyps:r.hyps ~lprems:r.lprems ~concl:r.concl ~proof:r.proof ~guards:r.guards)
      (topo "théorèmes" nodes) in
  let own_syms = List.map (fun (x, _) -> Hashtbl.find env.syms x) own_defs in
  let fi_defs = defs @ own_syms in
  let fi_deltas = deltas @ List.map (fun (_, d) -> d.d_delta) own_defs in
  (* les preuves (phase 6) *)
  let (n, p) = th.ti_order in
  let (ttbl, tct, rt) = theory_tables th in
  let tbl = ttbl @ List.map (fun d -> d.sdecl) fi_defs and ct = tct @ fi_deltas in
  let rules = Hashtbl.create 64 in
  List.iter (fun r -> Hashtbl.replace rules r.K.rt_name (Proof.rinfo_of_template r)) rt;
  List.iter (fun t -> Hashtbl.replace rules t.th_name (Proof.rinfo_of_thm t)) thms;
  let used_mods = List.fold_left (fun acc u -> union (fun m -> m.Proof.mc_tpl.K.ct_name) acc u.fi_mods)
      [] used in
  let cv = { Proof.cv_env = env; cv_convs = ct; cv_order = th.ti_order; cv_mods = used_mods } in
  let own_mods = List.map (fun ((l, n), _, _, _, _, _, _, _) ->
      if List.exists (fun m -> m.Proof.mc_tpl.K.ct_name = n) used_mods then
        Loc.error l "conversion modulo « %s » déjà déclarée dans un formal utilisé" n;
      let t = List.find (fun (t : thm) -> t.th_name = n ^ "_l2r") own_thms in
      { Proof.mc_tpl = { K.ct_name = n; ct_arity = List.length t.th_pnames; ct_guards = t.th_guards;
                         ct_ctx = t.th_ctx; ct_lhs = List.hd t.th_hyps; ct_rhs = t.th_concl };
        mc_l2r = n ^ "_l2r"; mc_r2l = n ^ "_r2l" }) own_convs in
  let used_entries =
    List.fold_left (fun acc u -> union fst acc u.fi_dentries) [] used in
  let ds = ref (List.rev_map snd used_entries) in      (* le plus récent en tête *)
  let own_entries = ref [] and reports = ref [] in
  List.iter (fun (t : thm) ->
      let r = Proof.prove_theorem env rules cv t in
      let d = { K.dt_name = t.th_name; dt_arity = List.length t.th_pnames; dt_guards = t.th_guards;
                dt_ctx = t.th_ctx; dt_hyps = t.th_hyps; dt_lprems = t.th_lprems; dt_concl = t.th_concl;
                dt_proof = r.Proof.pr_proof } in
      let checked = t.th_pnames = [] in
      if checked && not (K.entry_ok n p tbl ct (K.rules_of n p tbl ct rt !ds) d) then
        raise (Kernel_disagrees (t.th_loc, "la preuve de " ^ t.th_name));
      let e = if checked then K.Dchecked d else K.Dlazy d in
      ds := e :: !ds;
      own_entries := (t.th_name, e) :: !own_entries;
      let (a, b) = t.th_order and (c, d') = r.Proof.pr_order in
      reports := (t.th_name, { pf_order = (max a c, max b d'); pf_checked = checked;
                               pf_size = Proof.size r.Proof.pr_proof }) :: !reports;
      Hashtbl.replace rules t.th_name (Proof.rinfo_of_thm t))
    own_thms;
  if not (K.valid_b n p tbl ct rt !ds) then
    raise (Kernel_disagrees (fst f.fname, "la table des théorèmes de " ^ name));
  { fi_name = name; fi_path = f.path; fi_theory = th;
    fi_defs; fi_deltas;
    fi_thms = thms @ own_thms; fi_own_defs = own_defs; fi_own_thms = own_thms; fi_env = env;
    fi_dentries = used_entries @ List.rev !own_entries; fi_proofs = List.rev !reports;
    fi_mods = used_mods @ own_mods; fi_own_mods = List.map (fun m -> m.Proof.mc_tpl.K.ct_name) own_mods }

(* ---------- Fichiers translate (traduction identité) ---------- *)

let order_le (n1, p1) (n2, p2) =
  let le a b = match a, b with
    | _, K.Omega -> true | K.Omega, K.Fin _ -> false | K.Fin a, K.Fin b -> a <= b in
  le n1 n2 && le p1 p2

(* La forme d'une règle dérivée vue comme règle : prémisses H puis L,
   comme loc_rrule dans Kernel.v. *)
let dshape (d : K.dtemplate) =
  (d.K.dt_arity, d.K.dt_guards, d.K.dt_ctx,
   List.map (fun h -> { K.tp_ext = []; tp_hyps = []; tp_goal = h }) d.K.dt_hyps
   @ List.map snd d.K.dt_lprems,
   d.K.dt_concl)

let rshape (r : K.rtemplate) = (r.K.rt_arity, r.K.rt_guards, r.K.rt_ctx, r.K.rt_prems, r.K.rt_concl)

let elab_translate infos (f : file) : translate_info =
  let name = snd f.fname in
  let l0 = fst f.fname in
  let t1 = get_theory infos (Option.get f.from_) in
  let t2 = get_theory infos (Option.get f.on_) in
  (* 1. la signature et l'ordre de T₁ sont inclus dans ceux de T₂ *)
  if not (List.mem t1.ti_sig.si_name t2.ti_sig.si_anc) then
    Loc.error l0 "la signature %s de %s n'est pas incluse dans %s, celle de %s"
      t1.ti_sig.si_name t1.ti_name t2.ti_sig.si_name t2.ti_name;
  if not (order_le t1.ti_order t2.ti_order) then
    Loc.error l0 "l'ordre %s de %s dépasse l'ordre %s de %s" (Sorts.show_order t1.ti_order)
      t1.ti_name (Sorts.show_order t2.ti_order) t2.ti_name;
  let transported = List.map (fun (l, x) ->
      let u = get_formal infos (l, x) in
      if not (List.mem u.fi_theory.ti_name t1.ti_anc) then
        Loc.error l "%s est sur la théorie %s, qui n'est pas incluse dans %s"
          x u.fi_theory.ti_name t1.ti_name;
      u) f.parents in
  (* 2. les définitions δ de T₁ et des formal transportés : identiques dans
     T₂, ou ajoutées (une définition n'a rien à prouver) *)
  let (_, ct2, rt2) = theory_tables t2 in
  let defs1 = List.fold_left (fun acc u -> union (fun d -> d.sdecl.K.sd_name) acc u.fi_defs)
      t1.ti_defs transported in
  let deltas1 = List.fold_left (fun acc u -> union (fun c -> c.K.ct_name) acc u.fi_deltas)
      t1.ti_deltas transported in
  let added = List.filter (fun d ->
      let x = d.sdecl.K.sd_name in
      let delta = List.find (fun c -> c.K.ct_name = x) deltas1 in
      match Hashtbl.find_opt t2.ti_env.syms x with
      | None -> true
      | Some d2 ->
          let same_delta = List.exists (fun c -> c = delta) ct2 in
          if d2.sdecl <> d.sdecl || not same_delta then
            Loc.error l0 "la définition « %s » de %s n'est pas celle de %s" x d.sorigin t2.ti_name;
          false) defs1 in
  let added_deltas = List.map (fun d ->
      List.find (fun c -> c.K.ct_name = d.sdecl.K.sd_name) deltas1) added in
  let imported = { fi_name = name; fi_path = f.path; fi_theory = t2; fi_defs = added;
                   fi_deltas = added_deltas; fi_thms = []; fi_own_defs = []; fi_own_thms = [];
                   fi_env = t2.ti_env; fi_dentries = []; fi_proofs = []; fi_mods = [];
                   fi_own_mods = [] } in
  (* 3. le fichier lui-même : un formal sur T₂ (obligations, lemmes) *)
  let fi = elab_formal_in f t2 [imported] in
  let own = List.map (fun (x, e) -> (x, K.dentry_t e)) fi.fi_dentries in
  (* 4. les obligations : chaque règle de T₁ est une règle de T₂, ou une
     règle dérivée du fichier de même énoncé *)
  let (_, _, rt1) = theory_tables t1 in
  let obligations = List.filter_map (fun (r : K.rtemplate) ->
      let x = r.K.rt_name in
      match List.find_opt (fun r2 -> r2.K.rt_name = x) rt2 with
      | Some r2 ->
          if r2 <> r then
            Loc.error l0 "la règle « %s » n'a pas le même énoncé dans %s et dans %s (le renommage n'est pas encore possible)"
              x t1.ti_name t2.ti_name;
          None
      | None ->
          (match List.assoc_opt x own with
           | None ->
               Loc.error l0 "obligation : la règle « %s » de %s n'est pas une règle de %s ; la prouver ici (rule %s … proof … qed)"
                 x t1.ti_name t2.ti_name x
           | Some d ->
               if dshape d <> rshape r then
                 (let t = List.find (fun (t : thm) -> t.th_name = x) fi.fi_own_thms in
                  Loc.error t.th_loc "« %s » n'a pas l'énoncé de la règle « %s » de %s (mêmes métavariables, dans le même ordre, mêmes prémisses et conclusion)"
                    x x t1.ti_name);
               Some x)) rt1 in
  (* 5. les entrées transportées, revérifiées dans T₂ *)
  let (n, p) = t2.ti_order in
  let (tbl, ct, rt) = formal_tables fi in
  let entries = List.fold_left (fun acc u -> union fst acc u.fi_dentries) [] transported in
  let ds = ref (List.rev_map snd fi.fi_dentries) in
  List.iter (fun (x, e) ->
      if List.mem_assoc x own then
        Loc.error l0 "« %s » est à la fois un théorème transporté et un théorème de %s" x name;
      (match e with
       | K.Dchecked d ->
           if not (K.entry_ok n p tbl ct (K.rules_of n p tbl ct rt !ds) d) then
             Loc.error l0 "le théorème « %s » ne se revérifie pas dans %s" x t2.ti_name
       | K.Dlazy _ -> ());
      ds := e :: !ds) entries;
  if not (K.valid_b n p tbl ct rt !ds) then
    raise (Kernel_disagrees (l0, "la table des théorèmes de " ^ name));
  let thms = List.fold_left (fun acc u -> union (fun t -> t.th_name) acc u.fi_thms) [] transported in
  let mods = List.fold_left (fun acc u -> union (fun m -> m.Proof.mc_tpl.K.ct_name) acc u.fi_mods)
      [] transported in
  let fi = { fi with fi_thms = fi.fi_thms @ thms; fi_dentries = fi.fi_dentries @ entries;
                     fi_mods = union (fun m -> m.Proof.mc_tpl.K.ct_name) fi.fi_mods mods } in
  { tr_fi = fi; tr_from = t1; tr_transported = List.map snd f.parents; tr_entries = entries;
    tr_obligations = obligations; tr_added = added }

(* ---------- Confrontation avec le noyau extrait ---------- *)

let kernel_check (i : info) =
  match i with
  | ISig _ -> ()
  | ITheory ti ->
      let (n, p) = ti.ti_order in
      let (tbl, ct, rt) = theory_tables ti in
      List.iter (function
          | IDef (x, d) ->
              if d.d_delta.K.ct_arity = 0 && not (K.kconv_ok n p tbl ct x) then
                raise (Kernel_disagrees (Loc.dummy, "définition " ^ x))
          | IRule (x, _, r, _) ->
              if r.K.rt_arity = 0 && not (K.krule_ok n p tbl rt x) then
                raise (Kernel_disagrees (Loc.dummy, "règle " ^ x)))
        ti.ti_items
  | IFormal fi | ITranslate { tr_fi = fi; _ } ->
      let (n, p) = fi.fi_theory.ti_order in
      let (tbl, ct, _) = formal_tables fi in
      List.iter (fun (x, d) ->
          if d.d_delta.K.ct_arity = 0 && not (K.kconv_ok n p tbl ct x) then
            raise (Kernel_disagrees (Loc.dummy, "définition " ^ x))) fi.fi_own_defs;
      List.iter (fun t ->
          if t.th_pnames = [] && not (K.kform_ok n p tbl t.th_ctx t.th_hyps t.th_concl) then
            raise (Kernel_disagrees (t.th_loc, "énoncé de " ^ t.th_name))) fi.fi_own_thms

(* ---------- Chargement ---------- *)

let source_ext p =
  List.exists (Filename.check_suffix p) [".sig"; ".theory"; ".formal"; ".translate"]

let expand_paths paths =
  List.concat_map (fun p ->
      if Sys.is_directory p then
        Sys.readdir p |> Array.to_list |> List.sort compare
        |> List.filter source_ext |> List.map (Filename.concat p)
      else [p]) paths

let check_ext (f : file) =
  let expected = "." ^ kind_name f.kind in
  if not (Filename.check_suffix f.path expected) then
    Loc.error (fst f.fname) "un fichier %s doit avoir l'extension %s" (kind_name f.kind) expected

let load (paths : string list) : project =
  let files = List.map Parse.parse_path (expand_paths paths) in
  List.iter check_ext files;
  let byname = Hashtbl.create 16 in
  List.iter (fun f ->
      let (l, x) = f.fname in
      match Hashtbl.find_opt byname x with
      | Some g -> Loc.error l "« %s » est déjà déclaré dans %s" x g.path
      | None -> Hashtbl.replace byname x f) files;
  let deps f = (match f.on_ with Some n -> [n] | None -> [])
               @ (match f.from_ with Some n -> [n] | None -> []) @ f.parents in
  List.iter (fun f -> List.iter (fun (l, x) ->
      if not (Hashtbl.mem byname x) then Loc.error l "« %s » introuvable" x) (deps f)) files;
  let nodes = List.map (fun f -> (snd f.fname, fst f.fname, List.map snd (deps f))) files in
  let order_ = topo "fichiers" nodes in
  let infos = Hashtbl.create 16 in
  List.iter (fun x ->
      let f = Hashtbl.find byname x in
      let i = match f.kind with
        | KSig -> ISig (elab_sig infos f)
        | KTheory -> ITheory (elab_theory infos f)
        | KFormal -> IFormal (elab_formal infos f)
        | KTranslate -> ITranslate (elab_translate infos f) in
      kernel_check i;
      Hashtbl.replace infos x i) order_;
  { files; infos; order_ }

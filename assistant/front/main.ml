(* sfc : vérifie un ensemble de fichiers .sig, .theory, .formal : analyse,
   élaboration des énoncés et des preuves, vérification par le noyau extrait. *)

open Project
module K = Sfkernel.Kernel

let pr = Printf.printf

let order_str (n, p) = Printf.sprintf "(%d,%d)" n p

let report_formal (f : formal_info) =
    if f.fi_own_mods <> [] then
      pr "  conversions modulo (actives dans les formal qui utilisent %s) : %s\n" f.fi_name
        (String.concat ", " f.fi_own_mods);
    List.iter (fun (x, d) -> pr "  def %s : ordre minimal %s\n" x (order_str d.Elab.d_order))
      f.fi_own_defs;
    List.iter (fun (t : Elab.thm) ->
        let (hyps, concl) = t.th_stmt in
        let ctx = match t.th_ctxsurf with
          | [] -> ""
          | c -> "[" ^ String.concat ", " (List.map (fun ((_, x), ty) -> x ^ " : " ^ Pp.ty ty) c) ^ "] " in
        let hs = match hyps with
          | [] -> if ctx = "" then "" else "|- "
          | _ -> String.concat ", " (List.mapi (fun i (_, h) ->
              List.nth t.th_hypnames i ^ " : " ^ Pp.term h) hyps) ^ " |- " in
        let mv = match t.th_mvsurf with [] -> "" | b -> " " ^ Pp.binders b in
        let ps = match t.th_pnames with [] -> "" | l -> "{" ^ String.concat ", " l ^ "}" in
        let r = List.assoc t.th_name f.fi_proofs in
        let (kw, ctx, hs) = match t.th_lprems with
          | [] -> ("theorem", ctx, hs)
          | _ ->
              let (_, lps) = List.split t.th_lprems in
              ignore lps;
              ("rule", "", String.concat " ; " (List.map fst t.th_lprems) ^ " ==> ") in
        pr "  %s %s%s%s : %s%s%s\n      ordre minimal %s (énoncé %s) ; preuve de %d nœud(s), %s\n"
          kw t.th_name ps mv ctx hs (Pp.term concl) (order_str r.pf_order) (order_str t.th_order)
          r.pf_size
          (if r.pf_checked then "vérifiée par le noyau"
           else "vérifiée par le noyau à chaque instance de sortes"))
      f.fi_own_thms

let report (p : project) =
  List.iter (fun x ->
      match Hashtbl.find p.infos x with
      | ISig s ->
          let (a, b, c) = s.si_own in
          pr "sig %s (%s) : %d sorte(s), %d symbole(s), %d conversion(s)\n"
            s.si_name s.si_path a b c
      | ITheory t ->
          pr "theory %s (%s) : sur %s, ordre %s, logique %s\n" t.ti_name t.ti_path
            t.ti_sig.si_name (Sorts.show_order t.ti_order)
            (if t.ti_classical then "classique" else "intuitionniste");
          List.iter (function
              | IDef (x, d) ->
                  pr "  def %s%s : ordre minimal %s\n" x
                    (if d.d_delta.K.ct_arity > 0 then " (paramétrée)" else "")
                    (order_str d.d_order)
              | IRule (x, ax, r, o) ->
                  pr "  %s %s%s : ordre minimal %s\n" (if ax then "axiom" else "rule") x
                    (if r.K.rt_arity > 0 then " (paramétrée)" else "") (order_str o))
            t.ti_items
      | IFormal f ->
          pr "formal %s (%s) : sur %s\n" f.fi_name f.fi_path f.fi_theory.ti_name;
          report_formal f
      | ITranslate t ->
          let f = t.tr_fi in
          pr "translate %s (%s) : de %s vers %s\n" f.fi_name f.fi_path t.tr_from.ti_name f.fi_theory.ti_name;
          if t.tr_added <> [] then
            pr "  définitions ajoutées : %s\n"
              (String.concat ", " (List.map (fun d ->
                   d.Elab.sdecl.K.sd_name ^ " (" ^ d.Elab.sorigin ^ ")") t.tr_added));
          report_formal f;
          pr "  obligations prouvées : %s\n" (match t.tr_obligations with [] -> "aucune" | l -> String.concat ", " l);
          pr "  transportés de %s, revérifiés dans %s : %d théorème(s)\n"
            (String.concat ", " t.tr_transported) f.fi_theory.ti_name (List.length t.tr_entries))
    p.order_

let usage () =
  prerr_endline "usage : sfc [check] FICHIERS-OU-DOSSIERS…";
  prerr_endline "        sfc rocq [-o DOSSIER] [--sf THEORIES] FICHIERS-OU-DOSSIERS…";
  exit 2

(* sfc rocq [-o DIR] [--sf DIR] FICHIERS… *)
let rocq_args args =
  let rec go out sf files = function
    | "-o" :: d :: r -> go d sf files r
    | "--sf" :: d :: r -> go out d files r
    | f :: r -> go out sf (f :: files) r
    | [] -> (out, sf, List.rev files) in
  go "rocq" "theories" [] args

let run () =
  let args = List.tl (Array.to_list Sys.argv) in
  let (mode, args) = match args with
    | "check" :: r -> (`Check, r)
    | "rocq" :: r -> (`Rocq, r)
    | r -> (`Check, r) in
  let (out, sf, args) = match mode with
    | `Rocq -> rocq_args args
    | `Check -> ("", "", args) in
  if args = [] then usage ();
  try
    let p = Project.load args in
    if mode = `Rocq then begin
      let ws = Rocq.generate ~dir:out ~sf p in
      List.iter (fun w -> pr "%s\n" (Filename.concat out w)) ws;
      pr "%d fichier(s) Rocq écrit(s) dans %s (compiler : cd %s && rocq makefile -f _CoqProject -o Makefile && make).\n"
        (List.length ws) out out;
      exit 0
    end;
    report p;
    let nthm = Hashtbl.fold (fun _ i acc -> match i with
        | IFormal f | ITranslate { tr_fi = f; _ } -> acc + List.length f.fi_proofs | _ -> acc) p.infos 0 in
    pr "%d fichier(s) vérifié(s), %d théorème(s) prouvé(s).\n" (List.length p.order_) nthm
  with
  | Loc.Error (l, msg) ->
      Printf.eprintf "%s: erreur : %s\n" (Loc.to_string l) msg; exit 1
  | Project.Kernel_disagrees (l, msg) ->
      Printf.eprintf "%s: erreur interne : le noyau refuse %s (élaboration incorrecte)\n"
        (Loc.to_string l) msg; exit 3
  | Sys_error msg -> Printf.eprintf "erreur : %s\n" msg; exit 1

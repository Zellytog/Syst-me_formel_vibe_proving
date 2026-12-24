(* sfc : vérifie un ensemble de fichiers .sig, .theory, .formal (phase 5 :
   analyse et élaboration des énoncés ; les preuves viendront en phase 6). *)

open Project
module K = Sfkernel.Kernel

let pr = Printf.printf

let order_str (n, p) = Printf.sprintf "(%d,%d)" n p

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
              pr "  theorem %s%s%s : %s%s%s\n      ordre minimal de l'énoncé %s\n" t.th_name ps mv ctx hs
                (Pp.term concl) (order_str t.th_order))
            f.fi_own_thms)
    p.order_

let usage () =
  prerr_endline "usage : sfc [check] FICHIERS-OU-DOSSIERS…";
  exit 2

let run () =
  let args = List.tl (Array.to_list Sys.argv) in
  let args = match args with "check" :: r -> r | r -> r in
  if args = [] then usage ();
  try
    let p = Project.load args in
    report p;
    pr "%d fichier(s) vérifié(s) (énoncés ; preuves : phase 6).\n" (List.length p.order_)
  with
  | Loc.Error (l, msg) ->
      Printf.eprintf "%s: erreur : %s\n" (Loc.to_string l) msg; exit 1
  | Project.Kernel_disagrees (l, msg) ->
      Printf.eprintf "%s: erreur interne : le noyau refuse %s (élaboration incorrecte)\n"
        (Loc.to_string l) msg; exit 3
  | Sys_error msg -> Printf.eprintf "erreur : %s\n" msg; exit 1

(* Génération Rocq (phase 7) : un fichier .v par fichier source.

   - sig : ses symboles et ses conversions, puis les tables complètes ;
   - theory : l'ordre, ses définitions (symbole et δ), ses axiomes et
     règles, les trois tables du noyau et l'énoncé « prouvable » ;
   - formal : ses définitions, ses théorèmes comme règles dérivées
     (dtemplate, avec la preuve élaborée par le front-end), la table des
     règles dérivées, sa validité établie une fois par vm_compute, puis un
     Theorem par théorème sans paramètre de sorte, sans autre calcul
     (Kernel.valid_provable).

   Le fichier généré ne contient que des données et deux preuves par
   réflexion par fichier formal : rien n'y est admis. *)

open Project
module K = Sfkernel.Kernel

(* ---------- Mise en page ---------- *)

type doc =
  | Atom of string
  | App of string * doc list            (* tête et arguments *)
  | List of doc list
  | Record of (string * doc) list

let width = 100

let rec flat = function
  | Atom s -> s
  | App (h, []) -> h
  | App (h, cs) -> String.concat " " (h :: List.map flat_arg cs)
  | List [] -> "[]"
  | List ds -> "[" ^ String.concat "; " (List.map flat ds) ^ "]"
  | Record fs -> "{| " ^ String.concat "; " (List.map (fun (f, d) -> f ^ " := " ^ flat d) fs) ^ " |}"

and flat_arg d = match d with App (_, _ :: _) -> "(" ^ flat d ^ ")" | _ -> flat d

let spaces n = String.make n ' '

(* Rendu à partir de la colonne ind (la première ligne est déjà indentée). *)
let rec render ind d =
  let f = flat d in
  if ind + String.length f <= width then f
  else
    match d with
    | Atom s -> s
    | App (h, []) -> h
    | App (h, cs) ->
        (* les premiers arguments sur la ligne de la tête tant qu'ils
           tiennent, les suivants un par ligne *)
        let i = ind + 2 in
        let rec head line = function
          | c :: r when r <> [] && ind + String.length line + 1 + String.length (flat_arg c) <= width ->
              head (line ^ " " ^ flat_arg c) r
          | r -> (line, r) in
        let (line, rest) = head h cs in
        line ^ String.concat "" (List.map (fun c -> "\n" ^ spaces i ^ render_arg i c) rest)
    | List [] -> "[]"
    | List ds ->
        let i = ind + 2 in
        "[ " ^ String.concat (";\n" ^ spaces i) (List.map (render i) ds) ^ " ]"
    | Record fs ->
        let i = ind + 3 in
        "{| " ^ String.concat (";\n" ^ spaces i)
          (List.map (fun (fl, d) ->
               let pre = fl ^ " := " in
               pre ^ render (i + String.length pre) d) fs) ^ " |}"

and render_arg ind d =
  match d with
  | App (_, _ :: _) -> "(" ^ render (ind + 1) d ^ ")"
  | _ -> render ind d

(* ---------- Données du noyau ---------- *)

let str s = Atom ("\"" ^ String.concat "\"\"" (String.split_on_char '"' s) ^ "\"")
let nat i = Atom (string_of_int i)
let boolean b = Atom (if b then "true" else "false")

let rec sexp (e : K.sexp) =
  match e with
  | K.SV i -> App ("sV", [ nat i ])
  | K.SB b -> App ("sB", [ str b ])
  | K.SOO -> Atom "sOO"
  | K.SArr (a, b) -> App ("sArr", [ sexp a; sexp b ])

let rec sspec (K.SSpec (d, c)) =
  match d with
  | [] -> App ("sι", [ sexp c ])
  | _ -> App ("SSpec", [ List (List.map sspec d); sexp c ])

let guard = function
  | K.GData e -> App ("gData", [ sexp e ])
  | K.GQuant e -> App ("gQuant", [ sexp e ])

let tsym (f : K.tsym) =
  match f with
  | K.TLam (a, b) -> App ("tLam", [ sexp a; sexp b ])
  | K.TApp (a, b) -> App ("tApp", [ sexp a; sexp b ])
  | K.TImp -> Atom "tImp" | K.TAnd -> Atom "tAnd" | K.TOr -> Atom "tOr"
  | K.TTop -> Atom "tTop" | K.TBot -> Atom "tBot"
  | K.TAll s -> App ("tAll", [ sexp s ])
  | K.TEx s -> App ("tEx", [ sexp s ])
  | K.TEq s -> App ("tEq", [ sexp s ])
  | K.TConst (c, ps) -> App ("tConst", [ str c; List (List.map sexp ps) ])

(* Avec les abréviations de Assistant/Gen.v et du prélude de TableSig. *)
let rec rtm (t : K.tsym K.rtm) =
  match t with
  | K.Rvar (i, K.Rnil) -> App ("v", [ nat i ])
  | K.Rvar (i, a) -> App ("var", [ nat i; List (rlist a) ])
  | K.Rsym (f, a) ->
      let l = rlist a in
      (match f, l with
       | K.TConst (c, []), _ -> App ("sc", [ str c; List l ])
       | K.TConst (c, ps), _ -> App ("scp", [ str c; List (List.map sexp ps); List l ])
       | K.TImp, [ x; y ] -> App ("timp", [ x; y ])
       | K.TAnd, [ x; y ] -> App ("tand", [ x; y ])
       | K.TOr, [ x; y ] -> App ("tor", [ x; y ])
       | K.TTop, [] -> Atom "ttop"
       | K.TBot, [] -> Atom "tbot"
       | K.TAll s, [ x ] -> App ("tall", [ sexp s; x ])
       | K.TEx s, [ x ] -> App ("tex", [ sexp s; x ])
       | K.TEq s, [ x; y ] -> App ("teq", [ sexp s; x; y ])
       | K.TLam (a, b), [ x ] -> App ("tlam", [ sexp a; sexp b; x ])
       | K.TApp (a, b), [ x; y ] -> App ("tapp", [ sexp a; sexp b; x; y ])
       | _ -> App ("rsym", [ tsym f; App ("ra", [ List l ]) ]))

and rlist = function
  | K.Rnil -> []
  | K.Rcons (t, r) -> rtm t :: rlist r

let tname ((nm, ps) : K.tname) = Atom ("(" ^ flat (str nm) ^ ", " ^ flat (List (List.map sexp ps)) ^ ")")

let rec ccert (c : (K.tsym, K.tname) K.ccert) =
  match c with
  | K.Cc_refl -> Atom "cc_refl"
  | K.Cc_rule (nm, v, dir) -> App ("crule", [ tname nm; List (rlist v); boolean dir ])
  | K.Cc_sym c -> App ("cc_sym", [ ccert c ])
  | K.Cc_trans (m, c1, c2) -> App ("cc_trans", [ rtm m; ccert c1; ccert c2 ])
  | K.Cc_cong cs -> App ("ccong", [ List (ccerts cs) ])

and ccerts = function
  | K.Cc_nil -> []
  | K.Cc_cons (c, r) -> ccert c :: ccerts r

let rec proof (p : Proof.kproof) =
  match p with
  | K.Pax i -> App ("pax", [ nat i ])
  | K.Pconv (c, f, q) -> App ("pconv", [ ccert c; rtm f; proof q ])
  | K.Prule (nm, v, qs) -> App ("pr", [ tname nm; List (rlist v); List (proofs qs) ])

and proofs = function
  | K.Pnil -> []
  | K.Pcons (q, r) -> proof q :: proofs r

let sdecl (d : K.sdecl) =
  Record [ ("sd_name", str d.K.sd_name); ("sd_arity", nat d.K.sd_arity);
           ("sd_guards", List (List.map guard d.K.sd_guards)); ("sd_spec", sspec d.K.sd_spec) ]

let ctemplate (c : K.ctemplate) =
  Record [ ("ct_name", str c.K.ct_name); ("ct_arity", nat c.K.ct_arity);
           ("ct_guards", List (List.map guard c.K.ct_guards));
           ("ct_ctx", List (List.map sspec c.K.ct_ctx));
           ("ct_lhs", rtm c.K.ct_lhs); ("ct_rhs", rtm c.K.ct_rhs) ]

let tpremise (p : K.tpremise) =
  Record [ ("tp_ext", List (List.map sspec p.K.tp_ext));
           ("tp_hyps", List (List.map rtm p.K.tp_hyps)); ("tp_goal", rtm p.K.tp_goal) ]

let rtemplate (r : K.rtemplate) =
  Record [ ("rt_name", str r.K.rt_name); ("rt_arity", nat r.K.rt_arity);
           ("rt_guards", List (List.map guard r.K.rt_guards));
           ("rt_ctx", List (List.map sspec r.K.rt_ctx));
           ("rt_prems", List (List.map tpremise r.K.rt_prems)); ("rt_concl", rtm r.K.rt_concl) ]

let dtemplate (d : K.dtemplate) =
  Record [ ("dt_name", str d.K.dt_name); ("dt_arity", nat d.K.dt_arity);
           ("dt_guards", List (List.map guard d.K.dt_guards));
           ("dt_ctx", List (List.map sspec d.K.dt_ctx));
           ("dt_hyps", List (List.map rtm d.K.dt_hyps));
           ("dt_lprems", List (List.map (fun (x, p) -> App ("pair", [ str x; tpremise p ])) d.K.dt_lprems));
           ("dt_concl", rtm d.K.dt_concl);
           ("dt_proof", proof d.K.dt_proof) ]

let bound = function K.Fin n -> "fin " ^ string_of_int n | K.Omega -> "omega"

(* ---------- Noms Rocq ---------- *)

let module_name kind name = Ast.kind_name kind ^ "_" ^ name

(* Les objets d'un fichier : Origine__s_nom (symbole), __c_ (conversion),
   __r_ (règle), __t_ (théorème comme règle dérivée). *)
let ident origin tag name = origin ^ "__" ^ tag ^ "_" ^ name

let keywords = [ "as"; "at"; "cofix"; "else"; "end"; "exists"; "exists2"; "fix"; "for";
                 "forall"; "fun"; "if"; "IF"; "in"; "let"; "match"; "mod"; "Prop"; "return";
                 "Set"; "SProp"; "then"; "Type"; "using"; "where"; "with"; "struct"; "Theorem";
                 "Lemma"; "Definition"; "Proof"; "Qed"; "is"; "Defined";
                 (* les noms utilisés par les fichiers générés *)
                 "v"; "var"; "sc"; "scp"; "ra"; "tlam"; "tapp"; "timp"; "tand"; "tor"; "ttop";
                 "tbot"; "tall"; "tex"; "teq"; "crule"; "ccong"; "pr"; "pax"; "pconv";
                 "cc_refl"; "cc_sym"; "cc_trans"; "sV"; "sB"; "sOO"; "sArr"; "SSpec"; "sι";
                 "gData"; "gQuant"; "dchecked"; "dlazy"; "fin"; "omega"; "tprovable"; "valid" ]

let thm_ident x =
  let ok_char c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')
                  || c = '_' || c = '\'' in
  let ok = x <> "" && String.for_all ok_char x && not (x.[0] >= '0' && x.[0] <= '9') in
  if ok && not (List.mem x keywords) then x else x ^ "_"

let origin_of tbl x = match Hashtbl.find_opt tbl x with Some (o, _) -> o | None -> "?"

(* ---------- Fichiers ---------- *)

let header (path : string) deps =
  let b = Buffer.create 1024 in
  Buffer.add_string b
    (Printf.sprintf "(** Généré par sfc à partir de %s : ne pas modifier. *)\n\n" (Filename.basename path));
  Buffer.add_string b "From Stdlib Require Import List String.\nImport ListNotations.\n";
  Buffer.add_string b "From SF.Functional Require Import Graded.\nFrom SF.Free Require Import Free.\n";
  Buffer.add_string b "From SF.Checker Require Import Raw Check Conv.\n";
  Buffer.add_string b "From SF.Assistant Require Import TableSig Kernel Gen.\n";
  if deps <> [] then
    Buffer.add_string b ("From SFGen Require Import " ^ String.concat " " deps ^ ".\n");
  Buffer.add_string b "\nLocal Open Scope string_scope.\n";
  Buffer.add_string b "Local Notation v i := (rvar i rnil).\n";
  b

let def b name ty d =
  let pre = Printf.sprintf "Definition %s : %s :=\n  " name ty in
  Buffer.add_string b (pre ^ render 2 d ^ ".\n\n")

let comment b s = Buffer.add_string b ("(** " ^ s ^ " *)\n")

let name_list l = List (List.map (fun x -> Atom x) l)

let gen_sig (s : sig_info) parents =
  let b = header s.si_path (List.map (module_name Ast.KSig) parents) in
  Buffer.add_string b (Printf.sprintf "\n(** * Signature %s *)\n\n" s.si_name);
  let own_syms = List.filter (fun d -> d.Elab.sorigin = s.si_name) s.si_syms in
  List.iter (fun d ->
      comment b (Printf.sprintf "symbole %s (ligne %d)" d.Elab.sdecl.K.sd_name d.Elab.sloc.Loc.line);
      def b (ident s.si_name "s" d.Elab.sdecl.K.sd_name) "sdecl" (sdecl d.Elab.sdecl)) own_syms;
  let corig c = origin_of s.si_env.Elab.convs c.K.ct_name in
  List.iter (fun c ->
      if corig c = s.si_name then begin
        comment b (Printf.sprintf "conversion %s" c.K.ct_name);
        def b (ident s.si_name "c" c.K.ct_name) "ctemplate" (ctemplate c)
      end) s.si_convs;
  comment b "Les tables complètes (signatures étendues comprises).";
  def b (s.si_name ^ "__table") "table"
    (name_list (List.map (fun d -> ident d.Elab.sorigin "s" d.Elab.sdecl.K.sd_name) s.si_syms));
  def b (s.si_name ^ "__convs") "ctable"
    (name_list (List.map (fun c -> ident (corig c) "c" c.K.ct_name) s.si_convs));
  Buffer.contents b

(* Les noms Rocq des définitions (symbole, δ) et des règles d'une théorie. *)
let def_names env (ds : Elab.symdecl list) =
  List.map (fun d -> ident d.Elab.sorigin "s" d.Elab.sdecl.K.sd_name) ds,
  List.map (fun d -> ident (origin_of env.Elab.convs d.Elab.sdecl.K.sd_name) "c" d.Elab.sdecl.K.sd_name) ds

let gen_theory (t : theory_info) parents =
  let deps = module_name Ast.KSig t.ti_sig.si_name :: List.map (module_name Ast.KTheory) parents in
  let b = header t.ti_path deps in
  let x = t.ti_name in
  let (n, p) = t.ti_order in
  Buffer.add_string b (Printf.sprintf "\n(** * Théorie %s : sur %s, ordre %s, logique %s *)\n\n"
                         x t.ti_sig.si_name (Sorts.show_order t.ti_order)
                         (if t.ti_classical then "classique" else "intuitionniste"));
  Buffer.add_string b (Printf.sprintf "Definition %s__n : bound := %s.\n" x (bound n));
  Buffer.add_string b (Printf.sprintf "Definition %s__p : bound := %s.\n" x (bound p));
  Buffer.add_string b
    (Printf.sprintf "Definition %s__hO : inb string %s__n %s__p tO = true := eq_refl.\n\n" x x x);
  List.iter (function
      | IDef (y, d) ->
          comment b (Printf.sprintf "définition %s : un symbole et sa conversion δ" y);
          def b (ident x "s" y) "sdecl" (sdecl d.Elab.d_sym);
          def b (ident x "c" y) "ctemplate" (ctemplate d.Elab.d_delta)
      | IRule (y, ax, r, _) ->
          comment b (Printf.sprintf "%s %s" (if ax then "axiome" else "règle") y);
          def b (ident x "r" y) "rtemplate" (rtemplate r))
    t.ti_items;
  let (dsyms, ddeltas) = def_names t.ti_env t.ti_defs in
  comment b "Les tables du noyau : constantes, conversions, règles.";
  Buffer.add_string b
    (Printf.sprintf "Definition %s__table : table :=\n  (%s__table ++ %s)%%list.\n\n" x t.ti_sig.si_name
       (render 2 (name_list dsyms)));
  Buffer.add_string b
    (Printf.sprintf "Definition %s__convs : ctable :=\n  (conv_prelude ++ %s__convs ++ %s)%%list.\n\n" x
       t.ti_sig.si_name (render 2 (name_list ddeltas)));
  let rnames = List.map (fun r -> ident (origin_of t.ti_env.Elab.rules r.K.rt_name) "r" r.K.rt_name)
      t.ti_rules in
  Buffer.add_string b
    (Printf.sprintf "Definition %s__rules : rtable :=\n  (%s ++ %s)%%list.\n\n" x
       (if t.ti_classical then "classical_prelude" else "intuitionistic_prelude")
       (render 2 (name_list rnames)));
  comment b "Γ ∣ Ξ ⊢ φ est dérivable dans la théorie.";
  Buffer.add_string b
    (Printf.sprintf "Definition %s__provable := tprovable %s__n %s__p %s__hO %s__table %s__convs %s__rules.\n"
       x x x x x x x);
  Buffer.contents b

let stmt_string (t : Elab.thm) =
  let (hyps, concl) = t.Elab.th_stmt in
  let ctx = match t.Elab.th_ctxsurf with
    | [] -> ""
    | c -> "[" ^ String.concat ", " (List.map (fun ((_, x), ty) -> x ^ " : " ^ Pp.ty ty) c) ^ "] " in
  let hs = match hyps with
    | [] -> if ctx = "" then "" else "|- "
    | _ -> String.concat ", " (List.mapi (fun i (_, h) ->
        List.nth t.Elab.th_hypnames i ^ " : " ^ Pp.term h) hyps) ^ " |- " in
  let mv = match t.Elab.th_mvsurf with [] -> "" | b -> " " ^ Pp.binders b in
  let ps = match t.Elab.th_pnames with [] -> "" | l -> "{" ^ String.concat ", " l ^ "}" in
  let hs = match t.Elab.th_lprems with
    | [] -> hs
    | l -> String.concat " ; " (List.map fst l) ^ " ==> " in
  Printf.sprintf "%s%s%s : %s%s%s" t.Elab.th_name ps mv ctx hs (Pp.term concl)

(* Les commentaires ne doivent pas contenir de fin de commentaire. *)
let safe s =
  let b = Buffer.create (String.length s) in
  String.iteri (fun i c ->
      Buffer.add_char b c;
      if c = '*' && i + 1 < String.length s && s.[i + 1] = ')' then Buffer.add_char b ' ') s;
  Buffer.contents b

(* tr : pour un fichier translate, la théorie source et les théorèmes
   transportés (qui reçoivent aussi un Theorem, énoncé dans T₂). *)
let gen_formal ?tr (f : formal_info) deps =
  let th = f.fi_theory in
  let b = header f.fi_path deps in
  let x = f.fi_name and tx = th.ti_name in
  (match tr with
   | None -> Buffer.add_string b (Printf.sprintf "\n(** * Fichier formal %s, sur %s *)\n\n" x tx)
   | Some (t1, transported, obligations) ->
       Buffer.add_string b
         (Printf.sprintf "\n(** * Traduction identité %s : de %s vers %s *)\n\n" x t1 tx);
       comment b (Printf.sprintf "Obligations (règles de %s prouvées dans %s) : %s.\n    Formal transportés, revérifiés dans %s : %s."
                    t1 tx (match obligations with [] -> "aucune" | l -> String.concat ", " l)
                    tx (match transported with [] -> "aucun" | l -> String.concat ", " l));
       Buffer.add_string b "\n");
  let transported_thm y = tr <> None && not (List.exists (fun (t : Elab.thm) -> t.Elab.th_name = y) f.fi_own_thms) in
  List.iter (fun (y, d) ->
      comment b (Printf.sprintf "définition %s : un symbole et sa conversion δ" y);
      def b (ident x "s" y) "sdecl" (sdecl d.Elab.d_sym);
      def b (ident x "c" y) "ctemplate" (ctemplate d.Elab.d_delta)) f.fi_own_defs;
  let (dsyms, ddeltas) = def_names f.fi_env f.fi_defs in
  comment b "Les tables : celles de la théorie, étendues par les définitions.";
  Buffer.add_string b
    (Printf.sprintf "Definition %s__table : table :=\n  (%s__table ++ %s)%%list.\n\n" x tx (render 2 (name_list dsyms)));
  Buffer.add_string b
    (Printf.sprintf "Definition %s__convs : ctable :=\n  (%s__convs ++ %s)%%list.\n\n" x tx (render 2 (name_list ddeltas)));
  let own = List.map (fun (t : Elab.thm) -> t.Elab.th_name) f.fi_own_thms in
  let entry_of y = List.assoc y f.fi_dentries in
  List.iter (fun (t : Elab.thm) ->
      let y = t.Elab.th_name in
      let r = List.assoc y f.fi_proofs in
      comment b (safe (Printf.sprintf "%s %s\n    ordre minimal %s ; preuve de %d nœud(s)%s"
                         (if t.Elab.th_lprems = [] then "théorème" else "règle dérivée (prémisses locales)")
                         (stmt_string t) (Sorts.show_order (K.Fin (fst r.pf_order), K.Fin (snd r.pf_order)))
                         r.pf_size
                         (if r.pf_checked then "" else " ; paramétré par des sortes : revérifié à chaque instance")));
      def b (ident x "t" y) "dtemplate" (dtemplate (K.dentry_t (entry_of y)))) f.fi_own_thms;
  (* la table, la plus récente en tête *)
  let entries = List.rev_map (fun (y, e) ->
      let o = if List.mem y own then x else
          (match List.find_opt (fun (t : Elab.thm) -> t.Elab.th_name = y) f.fi_thms with
           | Some t -> t.Elab.th_origin | None -> "?") in
      let id = ident o "t" y in
      match e with
      | K.Dchecked _ -> App ("dchecked", [ Atom id ])
      | K.Dlazy _ -> App ("dlazy", [ Atom id ])) f.fi_dentries in
  comment b "Les règles dérivées, la plus récente en tête.";
  def b (x ^ "__derived") "dtable" (List entries);
  let args = Printf.sprintf "%s__n %s__p %s__hO %s__table %s__convs %s__rules" tx tx tx x x tx in
  comment b "Validité : chaque théorème sans paramètre de sorte est vérifié ici, une fois.";
  Buffer.add_string b
    (Printf.sprintf "Lemma %s__valid : valid %s %s__derived.\nProof. apply valid_b_valid. vm_compute. reflexivity. Qed.\n\n"
       x args x);
  Buffer.add_string b (Printf.sprintf "Definition %s__provable := tprovable %s.\n\n" x args);
  let ne = List.length entries in
  List.iteri (fun i (y, e) ->
      if List.mem y own || transported_thm y then
        match e with
        | K.Dchecked d when d.K.dt_lprems <> [] ->
            (* règle dérivée : admissible (chkL_admissible), pas un énoncé tprovable *)
            ignore d
        | K.Dchecked _ ->
            let k = ne - 1 - i in
            let t = List.find (fun (t : Elab.thm) -> t.Elab.th_name = y) f.fi_thms in
            let id = ident t.Elab.th_origin "t" y in
            let tname = if transported_thm y then y ^ "_" ^ x else y in
            comment b (safe ((if transported_thm y then "transporté de " ^ t.Elab.th_origin ^ " : " else "")
                             ^ stmt_string t));

            let stmt = App (x ^ "__provable",
                            [ List (List.map sspec t.Elab.th_ctx); List (List.map rtm t.Elab.th_hyps);
                              rtm t.Elab.th_concl ]) in
            let pre = Printf.sprintf "Theorem %s :\n  " (thm_ident tname) in
            Buffer.add_string b
              (Printf.sprintf
                 "%s%s.\nProof. exact (Kernel.valid_provable %s %s__derived %d %s %s__valid Logic.eq_refl Logic.eq_refl). Qed.\n\n"
                 pre (render 2 stmt) args x k id x)
        | K.Dlazy _ -> ())
    f.fi_dentries;
  Buffer.contents b

(* ---------- Projet ---------- *)

let file_of_info (p : project) name =
  List.find (fun (f : Ast.file) -> snd f.Ast.fname = name) p.files

(* Écrit les fichiers .v dans dir, et un _CoqProject ; rend les noms
   écrits, dans l'ordre de compilation. *)
let generate ~(dir : string) ~(sf : string) (p : project) : string list =
  if not (Sys.file_exists dir) then Sys.mkdir dir 0o755;
  let modof y = module_name (file_of_info p y).Ast.kind y in
  (* les modules à importer : la théorie, les fichiers utilisés, puis tous
     ceux d'où viennent les définitions et les théorèmes des tables *)
  let formal_deps (fi : formal_info) first =
    let origins = List.map (fun d -> d.Elab.sorigin) fi.fi_defs
                  @ List.map (fun (t : Elab.thm) -> t.Elab.th_origin) fi.fi_thms in
    let l = first @ List.map modof origins in
    let l = List.filter (fun m -> m <> modof fi.fi_name) l in
    List.fold_left (fun acc m -> if List.mem m acc then acc else acc @ [m]) [] l in
  let written = List.map (fun x ->
      let f = file_of_info p x in
      let parents = List.map snd f.Ast.parents in
      let (m, content) =
        match Hashtbl.find p.infos x with
        | ISig s -> (module_name Ast.KSig x, gen_sig s parents)
        | ITheory t -> (module_name Ast.KTheory x, gen_theory t parents)
        | IFormal fi ->
            (modof x, gen_formal fi (formal_deps fi (modof fi.fi_theory.ti_name :: List.map modof parents)))
        | ITranslate t ->
            let fi = t.tr_fi in
            (modof x, gen_formal ~tr:(t.tr_from.ti_name, t.tr_transported, t.tr_obligations) fi
               (formal_deps fi (modof fi.fi_theory.ti_name :: modof t.tr_from.ti_name
                                :: List.map modof parents))) in
      let path = Filename.concat dir (m ^ ".v") in
      let oc = open_out path in
      output_string oc content; close_out oc;
      m ^ ".v") p.order_ in
  let oc = open_out (Filename.concat dir "_CoqProject") in
  Printf.fprintf oc "-Q %s SF\n-Q . SFGen\n\n%s\n" sf (String.concat "\n" written);
  close_out oc;
  written

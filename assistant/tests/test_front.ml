(* Tests du front-end (phase 5) : le corpus est accepté, et chaque fichier
   fautif est refusé avec le bon message. *)

open Sffront
module K = Sfkernel.Kernel

let failures = ref 0

let tmpdir () =
  let d = Filename.concat (Filename.get_temp_dir_name ())
      (Printf.sprintf "sfc_test_%d_%d" (Unix.getpid ()) (Random.bits ())) in
  Sys.mkdir d 0o755; d

(* Écrit les fichiers (nom, contenu) et charge le dossier. *)
let load files =
  let d = tmpdir () in
  List.iter (fun (n, s) ->
      let oc = open_out (Filename.concat d n) in output_string oc s; close_out oc) files;
  Project.load [d]

let contains s sub =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i + 1)) in go 0

let expect_error name files sub =
  match load files with
  | _ -> incr failures; Printf.printf "ÉCHEC %s : accepté, erreur « %s » attendue\n" name sub
  | exception Loc.Error (l, msg) ->
      if contains msg sub then Printf.printf "ok   %s : %s: %s\n" name (Loc.to_string l) msg
      else (incr failures; Printf.printf "ÉCHEC %s : « %s » au lieu de « %s »\n" name msg sub)

let expect_ok name files check =
  match load files with
  | p -> if check p then Printf.printf "ok   %s\n" name
    else (incr failures; Printf.printf "ÉCHEC %s : résultat inattendu\n" name)
  | exception Loc.Error (l, msg) ->
      incr failures; Printf.printf "ÉCHEC %s : %s: %s\n" name (Loc.to_string l) msg

let arith = ("arith.sig", {|
sig Arith
sort N
symbol zero : N
symbol succ : [N] -> N
symbol rec{s} : [s, [N, s] -> s, N] -> s   where data s
symbol k{s} : N
conv rec_zero{s} (z : s) (st : [N, s] -> s) :
  rec{s}(z, n r. st(n, r), zero) ~> z  where data s
|})

let ha extra = ("ha.theory", "theory HA on Arith\norder (2, 1)\nlogic intuitionistic\n" ^ extra)

let formal extra = ("f.formal", "formal F on HA\n" ^ extra)

let thm stmt = "theorem t : " ^ stmt ^ "\nproof h qed\n"

(* La grammaire : on relit l'énoncé et on le réaffiche (Pp met les
   parenthèses nécessaires, d'où la structure lue). *)
let expect_parse src expected =
  let f = Parse.parse_file "t.formal" ("formal F on T\ntheorem t : " ^ src ^ "\nproof h qed\n") in
  match f.Ast.decls with
  | [Ast.DTheorem r] ->
      let got = Pp.term r.Ast.concl in
      if got = expected then Printf.printf "ok   lecture : %s\n" src
      else (incr failures; Printf.printf "ÉCHEC lecture : %s donne %s au lieu de %s\n" src got expected)
  | _ -> incr failures; Printf.printf "ÉCHEC lecture : %s\n" src

let () =
  Random.self_init ();
  List.iter (fun (a, b) -> expect_parse a b) [
    ("A -> B -> C", "A -> B -> C");
    ("(A -> B) -> C", "(A -> B) -> C");
    ("A /\\ B \\/ C", "A /\\ B \\/ C");
    ("A /\\ (B \\/ C)", "A /\\ (B \\/ C)");
    ("~ A /\\ B", "~ A /\\ B");
    ("A <-> B -> C", "A <-> B -> C");
    ("a = b -> c = d", "a = b -> c = d");
    ("A /\\ forall x : N, B -> C", "A /\\ (forall x : N, B -> C)");
    ("~ forall x : N, A", "~ (forall x : N, A)");
    ("A -> ~ exists x y : N, x = y", "A -> ~ (exists x : N, exists y : N, x = y)");
    ("f (succ(x)) = f x y", "f succ(x) = f x y");
    ("succ((x)) = c{N, N -> N}(k r. r, (x))", "succ(x) = c{N, N -> N}(k r. r, x)");
    ("(fun x : N -> N. x zero) = g", "(fun x : N -> N. x zero) = g");
  ];
  (* le corpus *)
  (match Project.load ["../corpus"] with
   | p -> Printf.printf "ok   corpus : %d fichiers\n" (List.length p.Project.order_)
   | exception Loc.Error (l, m) ->
       incr failures; Printf.printf "ÉCHEC corpus : %s: %s\n" (Loc.to_string l) m);
  (* acceptés *)
  expect_ok "sucre, ordre minimal"
    [arith; ha ""; formal "theorem t : forall f : N -> N, (~ (f zero = zero) \\/ True) <-> True\nproof all_I(\\f. and_I(imp_I(\\h. top_I), imp_I(\\t. or_I2(top_I)))) qed\n"]
    (fun p -> match Hashtbl.find p.Project.infos "F" with
       | Project.IFormal f -> (List.hd f.Project.fi_own_thms).Elab.th_order = (2, 1)
       | _ -> false);
  expect_ok "noms d'hypothèses par défaut"
    [arith; ha ""; formal "theorem t (a b : N) : a = b, b = a, k : a = a |- a = b\nproof h qed\n"]
    (fun p -> match Hashtbl.find p.Project.infos "F" with
       | Project.IFormal f -> (List.hd f.Project.fi_own_thms).Elab.th_hypnames = ["h"; "h2"; "k"]
       | _ -> false);
  expect_ok "déclarations dans le désordre"
    [arith; ha "def b (n : N) : N := a(a(n))\ndef a (n : N) : N := succ(n)\n";
     formal "theorem u : a(zero) = succ(zero)\nproof all_E[n. a(n) = succ(n), zero](t) qed\n\
             theorem t : forall n : N, a(n) = succ(n)\nproof all_I(\\n. conv succ(n) = succ(n) by eq_refl) qed\n"]
    (fun _ -> true);
  expect_ok "définition paramétrée"
    [arith; ha "def iter{s} (z : s) (f : [s] -> s) (n : N) : s := rec{s}(z, k r. f(r), n) where data s\n";
     formal "theorem t : iter{N}(zero, x. succ(x), zero) = zero\nproof conv zero = zero by eq_refl qed\n"]
    (fun _ -> true);
  (* refusés *)
  expect_error "nom inconnu" [arith; ha ""; formal (thm "foo = zero")] "nom inconnu « foo »";
  expect_error "sortes" [arith; ha ""; formal (thm "succ(zero) = True")] "sorte N attendue, O trouvée";
  expect_error "arité" [arith; ha ""; formal (thm "succ(zero, zero) = zero")] "attend 1 argument(s), 2 donné(s)";
  expect_error "lieurs" [arith; ha ""; formal (thm "rec{N}(zero, k. succ(k), zero) = zero")]
    "2 lieur(s) attendu(s), 1 donné(s)";
  expect_error "lieurs absents" [arith; ha ""; formal (thm "rec{N}(zero, zero, zero) = zero")]
    "argument sous 2 lieur(s) attendu";
  expect_error "quantification au bord" [arith; ha ""; formal (thm "forall P : N -> O, True")]
    "n'est pas quantifiable à l'ordre (2,1)";
  expect_error "sorte absente" [arith; ha ""; formal (thm "(fun P : N -> O. True) = (fun P : N -> O. True)")]
    "n'existe pas à l'ordre (2,1)";
  expect_error "garde data" [arith; ha ""; formal (thm "rec{O}(True, k r. r, zero)")]
    "la garde « data O » n'est pas satisfaite";
  expect_error "sorte non déterminée" [arith; ha ""; formal (thm "k = zero")] "sorte non déterminée";
  expect_error "variable avec paramètres" [arith; ha ""; formal (thm "forall x : N, x{N} = x")]
    "est une variable";
  expect_error "fonction attendue" [arith; ha ""; formal (thm "zero zero = zero")] "fonction attendue";
  expect_error "cycle de définitions" [arith; ha "def a (n : N) : N := b(n)\ndef b (n : N) : N := a(n)\n"]
    "cycle de définitions : a -> b -> a";
  expect_error "cycle de théorèmes"
    [arith; ha ""; formal "theorem t : True\nproof u qed\ntheorem u : True\nproof t qed\n"]
    "cycle de théorèmes";
  expect_error "symbole répété" [("arith.sig", "sig A\nsort N\nsymbol z : N\nsymbol z : N\n")] "existe déjà";
  expect_error "règle du prélude" [arith; ha "axiom imp_I : True\n"] "existe déjà (prélude)";
  expect_error "hypothèses de même nom"
    [arith; ha ""; formal "theorem t (a : N) : a = a, h : a = a |- a = a\nproof h qed\n"]
    "hypothèse « h » nommée deux fois";
  expect_error "sorte inconnue" [("arith.sig", "sig A\nsymbol z : M\n")] "sorte inconnue « M »";
  expect_error "ordre absent" [arith; ("ha.theory", "theory HA on Arith\n")] "ordre non fixé";
  expect_error "p = 0" [arith; ("ha.theory", "theory HA on Arith\norder (1, 0)\n")] "p = 0";
  expect_error "théorème dans une théorie" [arith; ha (thm "True")] "théorème dans une théorie";
  expect_error "fichier inconnu" [arith; ("ha.theory", "theory HA on Arit\norder (1,1)\n")] "introuvable";
  expect_error "cycle de fichiers"
    [("a.sig", "sig A extends B\n"); ("b.sig", "sig B extends A\n")] "cycle de fichiers";
  expect_error "extension" [("a.theory", "sig A\n")] "doit avoir l'extension .sig";
  expect_error "théorie étendue sur une autre signature"
    [arith; ("b.sig", "sig B\nsort M\n"); ha "";
     ("t.theory", "theory T on B extends HA\n")] "n'est pas incluse dans B";
  expect_error "uses sur une autre théorie"
    [arith; ha ""; ("g.theory", "theory G on Arith\norder (1,1)\n");
     ("f1.formal", "formal F1 on G\n"); ("f2.formal", "formal F2 on HA uses F1\n")]
    "n'est pas incluse dans HA";
  expect_error "hypothèse nommée sans |-" [arith; ha ""; formal "theorem t : h : True\nproof h qed\n"]
    "hypothèse nommée sans";
  expect_error "syntaxe" [arith; ha ""; formal (thm "zero = ")] "erreur de syntaxe : « proof » inattendu";
  expect_error "lieurs mal formés" [arith; ha ""; formal (thm "rec{N}(zero, succ(k) r. r, zero) = zero")]
    "lieurs attendus avant « . »";
  expect_error "commentaire" [("a.sig", "sig A (* non fermé\n")] "commentaire non terminé";
  (* ---------- Preuves (phase 6) ---------- *)
  let add_def = "def add (m n : N) : N := rec{N}(m, k r. succ(r), n)\n" in
  let proof_of name = function
    | p -> (match Hashtbl.find p.Project.infos "F" with
        | Project.IFormal f -> List.assoc name f.Project.fi_proofs
        | _ -> raise Not_found) in
  expect_ok "inférence des instances"
    [arith; ha add_def; formal {|
theorem refl_n (a : N) : a = a
proof eq_refl qed
theorem conv_refl : add(zero, zero) = zero
proof eq_refl qed
theorem sym (a b : N) : a = b |- b = a
proof eq_subst[x. x = a, _, _](h, eq_refl) qed
theorem sym_abs (a b : N) : a = b |- b = a
proof eq_subst(h, eq_refl) qed
theorem and_comm (A B : O) : A /\ B |- B /\ A
proof and_I(and_E2(h), and_E1(h)) qed
theorem imp_self : forall n : N, n = n -> n = n
proof all_I(\n. imp_I(\h. h)) qed
theorem ex_elim : (exists n : N, n = zero) -> exists m : N, m = zero
proof imp_I(\h. ex_E(h, \n hn. ex_I[m. m = zero, n](hn))) qed
theorem use_sym (a b : N) : a = b |- b = a
proof sym(h) qed
|}]
    (fun p -> (proof_of "sym" p).Project.pf_checked);
  expect_ok "conversion implicite d'une hypothèse"
    [arith; ha add_def; formal "theorem t (n : N) : add(n, zero) = zero |- n = zero\nproof h qed\n"]
    (fun _ -> true);
  expect_ok "logique classique"
    [arith; ("pa.theory", "theory PA on Arith\norder (2, 1)\nlogic classical\n");
     ("f.formal", "formal F on PA\ntheorem dn (A : O) : ~ ~ A |- A\n\
                   proof or_E(em[A], \\a. a, \\na. bot_E(imp_E(h, na))) qed\n")]
    (fun _ -> true);
  expect_ok "théorème paramétré par une sorte"
    [arith; ha ""; formal {|
theorem eq_sym{s} (a b : s) : a = b |- b = a  where quant s
proof eq_subst[x. x = a, a, b](h, eq_refl) qed
theorem fsym : forall f : N -> N, f zero = f zero
proof all_I(\f. eq_sym{N}[f zero, f zero](eq_refl)) qed
|}]
    (fun p -> not (proof_of "eq_sym" p).Project.pf_checked);
  expect_error "théorème paramétré : garde"
    [arith; ha ""; formal {|
theorem eq_sym{s} (a b : s) : a = b |- b = a  where quant s
proof eq_subst[x. x = a, a, b](h, eq_refl) qed
theorem bad : forall P : N -> O, True
proof top_I qed
|}] "n'est pas quantifiable";
  expect_ok "ordre minimal venu de la preuve"
    [arith; ha ""; formal {|
theorem tf : forall f : N -> N, f zero = f zero
proof all_I(\f. eq_refl) qed
theorem t : zero = zero
proof all_E[f. f zero = f zero, fun x : N. zero](tf) qed
|}]
    (fun p -> (proof_of "t" p).Project.pf_order = (2, 1));
  let sym_with pr =
    [arith; ha ""; formal ("theorem s (a b : N) : a = b |- b = a\nproof " ^ pr ^ " qed\n")] in
  expect_error "hypothèse inadaptée" (sym_with "h") "l'hypothèse « h » prouve « a = b », mais le but est « b = a »";
  expect_error "conv non convertible" (sym_with "conv a = a by eq_refl") "« conv » annonce « a = a »";
  expect_error "formes normales"
    [arith; ha add_def; formal "theorem t : add(zero, zero) = succ(zero)\nproof eq_refl qed\n"]
    "formes normales différentes : « zero = zero » et « zero = succ(zero) »";
  expect_error "règle inconnue" (sym_with "foo") "règle, théorème ou hypothèse inconnu « foo »";
  expect_error "instance non inférable" (sym_with "eq_subst[x. x = a, _, _](eq_refl, eq_refl)")
    "impossible d'inférer « t1 » (instance n°2 de « eq_subst »)";
  expect_error "conclusion" (sym_with "and_I(h, h)") "la conclusion de « and_I », « ?A /\\ ?B »";
  expect_error "sous-preuves" (sym_with "eq_refl(h)") "« eq_refl » attend 0 sous-preuve(s), 1 donnée(s)";
  expect_error "instances" (sym_with "eq_refl[a, b]") "« eq_refl » attend 1 instance(s), 2 donnée(s)";
  expect_error "sortes de la règle" (sym_with "eq_refl{N, N}") "attend 1 paramètre(s) de sorte, 2 donné(s)";
  expect_error "hypothèse appliquée" (sym_with "h(h)") "« h » est une hypothèse";
  expect_error "trop de noms" (sym_with "eq_subst[x. x = a, a, b](\\x y. h, eq_refl)")
    "2 nom(s) donné(s), la prémisse lie 0 variable(s) et 0 hypothèse(s)";
  expect_error "sous-preuve synthétisée"
    [arith; ha ""; formal "theorem t (a b : N) : a = b, h2 : True |- a = a\nproof eq_subst[x. a = a, _, _](h2, eq_refl) qed\n"]
    "cette sous-preuve prouve « True », mais « eq_subst » attend « ?t1 = ?t2 »";
  expect_error "sorte de la preuve"
    [arith; ha ""; formal "theorem t : True\nproof all_E{N -> O}[x. True, fun n : N. True](all_I(\\x. top_I)) qed\n"]
    "n'est pas quantifiable à l'ordre (2,1)";
  (* ---------- Rejets (phase 8) ---------- *)
  (* variable propre : l'hypothèse sur a ne parle pas de la variable de ∀I *)
  expect_error "variable propre"
    [arith; ha ""; formal "theorem t (a : N) : a = zero |- forall x : N, x = zero\nproof all_I(\\x. h) qed\n"]
    "l'hypothèse « h » prouve « a = zero », mais le but est « x = zero »";
  expect_error "variable propre (∃E)"
    [arith; ha ""; formal "theorem t : (exists n : N, n = zero) -> zero = succ(zero)\n\
                           proof imp_I(\\h. ex_E(h, \\n hn. hn)) qed\n"]
    "l'hypothèse « hn » prouve « n = zero », mais le but est « zero = succ(zero) »";
  (* ordre trop petit : l'énoncé, puis la preuve seule *)
  let h11 = ("h1.theory", "theory H1 on Arith\norder (1, 1)\n") in
  expect_error "ordre trop petit (énoncé)"
    [arith; h11; ("f.formal", "formal F on H1\ntheorem t : exists f : N -> N, True\nproof top_I qed\n")]
    "n'est pas quantifiable à l'ordre (1,1)";
  expect_error "ordre trop petit (preuve)"
    [arith; h11; ("f.formal", "formal F on H1\ntheorem t : True\n\
                               proof all_E{N -> N}[f. True, fun x : N. x](all_I(\\f. top_I)) qed\n")]
    "n'est pas quantifiable à l'ordre (1,1)";
  expect_ok "le même théorème à l'ordre (2,1)"
    [arith; ha ""; formal "theorem t : True\nproof all_E{N -> N}[f. True, fun x : N. x](all_I(\\f. top_I)) qed\n"]
    (fun p -> (proof_of "t" p).Project.pf_order = (2, 1));
  expect_error "preuve fausse"
    [arith; ha ""; formal "theorem t : forall n : N, n = zero\nproof all_I(\\n. eq_refl) qed\n"]
    "« eq_refl » prouve « n = n », mais le but est « n = zero »";
  (* le noyau seul refuse la variable propre : a = 0 ⊢ ∀x. x = 0 par ∀I et l'hypothèse *)
  (let tbl = List.map (fun (n, sp) -> { K.sd_name = n; sd_arity = 0; sd_guards = []; sd_spec = sp })
       [("zero", K.SSpec ([], K.SB "N"))] in
   let zero = K.Rsym (K.TConst ("zero", []), K.Rnil) in
   let eq a b = K.Rsym (K.TEq (K.SB "N"), K.Rcons (a, K.Rcons (b, K.Rnil))) in
   let v i = K.Rvar (i, K.Rnil) in
   let d = { K.dt_name = "bad"; dt_arity = 0; dt_guards = []; dt_ctx = [K.SSpec ([], K.SB "N")];
             dt_hyps = [eq (v 0) zero]; dt_lprems = [];
             dt_concl = K.Rsym (K.TAll (K.SB "N"), K.Rcons (eq (v 0) zero, K.Rnil));
             dt_proof = K.Prule (("all_I", [K.SB "N"]), K.Rcons (eq (v 0) zero, K.Rnil),
                                 K.Pcons (K.Pax 0, K.Pnil)) } in
   let rt = K.intuitionistic_prelude in
   let ro = K.rules_of (K.Fin 2) (K.Fin 1) tbl K.conv_prelude rt [] in
   if K.entry_ok (K.Fin 2) (K.Fin 1) tbl K.conv_prelude ro d then
     (incr failures; print_endline "ÉCHEC noyau : variable propre acceptée")
   else print_endline "ok   noyau : variable propre refusée");
  (* règles dérivées à prémisses locales (I1′) *)
  (let ind = "rule induction (P : [N] -> O) (t : N) :\n  |- P(zero) ; [n : N] P(n) |- P(succ(n)) ==> P(t)\n" in
   let ind_all = "rule ind_all (P : [N] -> O) :\n  base : |- P(zero) ;\n  step : [n : N] P(n) |- P(succ(n))\n  ==> forall n : N, P(n)\nproof\n  all_I{N}[n. P(n)](\\n. induction[k. P(k), n](base, \\k ih. step[k](ih)))\nqed\n" in
   expect_ok "règle dérivée à prémisses locales" [arith; ha ind; formal (ind_all ^
     "theorem t : forall n : N, n = n\nproof ind_all[k. k = k](eq_refl, \\k ih. eq_refl) qed\n")]
     (fun p -> match Hashtbl.find p.Project.infos "F" with
        | Project.IFormal f -> List.length f.Project.fi_own_thms = 2
        | _ -> false);
   expect_error "prémisse locale mal utilisée" [arith; ha ind; formal
     "rule bad (P : [N] -> O) :\n  base : |- P(zero) ==> P(succ(zero))\nproof base qed\n"]
     "non convertibles";
   expect_error "prémisse locale : pas de sorte" [arith; ha ind; formal
     "rule bad (P : [N] -> O) :\n  base : |- P(zero) ==> P(zero)\nproof base{N} qed\n"]
     "pas de paramètre de sorte";
   expect_error "règle non prouvée dans un formal" [arith; ha ind; formal
     "rule bad (P : [N] -> O) : |- P(zero) ==> P(zero)\n"]
     "règle non prouvée";
   expect_error "règle prouvée dans une théorie" [arith; ha (ind ^
     "rule bad (P : [N] -> O) : base : |- P(zero) ==> P(zero)\nproof base qed\n")]
     "règle prouvée dans une théorie");
  (* traductions identité (I2′) *)
  (let ind = "rule induction (P : [N] -> O) (t : N) :\n  |- P(zero) ; [n : N] P(n) |- P(succ(n)) ==> P(t)\n" in
   let hau extra = ("hau.theory", "theory HAU on Arith\norder (2, 1)\nlogic intuitionistic\n" ^
     "rule ind_univ (P : [N] -> O) : |- P(zero) ; [n : N] P(n) |- P(succ(n)) ==> forall n : N, P(n)\n" ^ extra) in
   let base = ("b.formal", "formal B on HA\ntheorem t : forall n : N, n = n\nproof all_I(\\n. eq_refl) qed\n") in
   let tr body = ("t.translate", "translate X from HA to HAU transports B\n" ^ body) in
   let ob = "rule induction (P : [N] -> O) (t : N) :\n  base : |- P(zero) ; step : [n : N] P(n) |- P(succ(n)) ==> P(t)\nproof all_E{N}[n. P(n), t](ind_univ[k. P(k)](base, \\n h. step[n](h))) qed\n" in
   expect_ok "traduction identité" [arith; ha ind; hau ""; base; tr ob;
       ("u.formal", "formal U on HAU uses X\ntheorem u : zero = zero\nproof all_E[k. k = k, zero](t) qed\n")]
     (fun p -> match Hashtbl.find p.Project.infos "X" with
        | Project.ITranslate t -> t.Project.tr_obligations = ["induction"] && List.length t.Project.tr_entries = 1
        | _ -> false);
   expect_error "traduction : obligation manquante" [arith; ha ind; hau ""; base; tr ""] "obligation";
   expect_error "traduction : obligation d'un autre énoncé" [arith; ha ind; hau ""; base;
       tr "rule induction (P : [N] -> O) : base : |- P(zero) ==> P(zero)\nproof base qed\n"]
     "n'a pas l'énoncé";
   expect_error "traduction : règle de même nom, autre énoncé" [arith; ha ind;
       hau "axiom induction : zero = zero\n"; base; tr ""]
     "pas le même énoncé";
   expect_error "traduction : définition différente" [arith; ha (ind ^ "def two : N := succ(succ(zero))\n");
       hau "def two : N := succ(zero)\n"; base; tr ob]
     "n'est pas celle de";
   expect_error "traduction : ordre trop grand" [arith; ha ind;
       ("hau.theory", "theory HAU on Arith\norder (1, 1)\nlogic intuitionistic\n"); base; tr ""]
     "dépasse l'ordre";
   expect_error "traduction : formal d'une autre théorie" [arith; ha ind; hau "";
       ("c.formal", "formal C on HAU\n"); ("t.translate", "translate X from HA to HAU transports C\n")]
     "n'est pas incluse dans HA");
  (* conversions modulo (I3′) *)
  (let assoc = "conv and_assoc (A B C : O) : (A /\\ B) /\\ C ~> A /\\ (B /\\ C)\nproof\n" ^
     "  and_I(and_E1[A, B](and_E1[A /\\ B, C](h)), and_I(and_E2[A, B](and_E1[A /\\ B, C](h)), and_E2[A /\\ B, C](h)))\n;\n" ^
     "  and_I(and_I(and_E1[A, B /\\ C](h), and_E1[B, C](and_E2[A, B /\\ C](h))), and_E2[B, C](and_E2[A, B /\\ C](h)))\nqed\n" in
   let m = ("m.formal", "formal M on HA\n" ^ assoc) in
   let user body = ("u.formal", "formal U on HA uses M\n" ^ body) in
   expect_ok "modulo : associativité sous ∀ et ⇒" [arith; ha ""; m;
       user "theorem t (A B C : O) : h : forall n : N, ((A /\\ B) /\\ C -> n = n) |- forall n : N, (A /\\ (B /\\ C) -> n = n)\nproof h qed\n"]
     (fun _ -> true);
   expect_error "modulo : pas sous une métavariable" [arith; ha ""; m;
       user "theorem t (X : [O] -> O) (A B C : O) : h : X((A /\\ B) /\\ C) |- X(A /\\ (B /\\ C))\nproof h qed\n"]
     "même modulo";
   expect_error "modulo : inactif dans le fichier qui déclare" [arith; ha "";
       ("m.formal", "formal M on HA\n" ^ assoc ^ "theorem t (A B C : O) : h : (A /\\ B) /\\ C |- A /\\ (B /\\ C)\nproof h qed\n")]
     "non convertibles";
   expect_error "modulo : conversion sans preuve" [arith; ha "";
       ("m.formal", "formal M on HA\nconv c (A : O) : A /\\ A ~> A\n")]
     "demande ses preuves";
   expect_error "modulo : preuve fausse" [arith; ha "";
       ("m.formal", "formal M on HA\nconv c (A B : O) : A /\\ B ~> A \\/ B\nproof or_I1(and_E1(h)) ; and_I(h, h) qed\n")]
     "";
   expect_error "modulo : conversion prouvée dans une signature" [("s.sig", "sig S\nconv c (A : O) : A ~> A\nproof h ; h qed\n")]
     "conversion prouvée dans une signature");
  (* le noyau seul : une prémisse locale ne prouve que sa propre conclusion *)
  (let tbl = List.map (fun (n, sp) -> { K.sd_name = n; sd_arity = 0; sd_guards = []; sd_spec = sp })
       [("zero", K.SSpec ([], K.SB "N")); ("succ", K.SSpec ([K.SSpec ([], K.SB "N")], K.SB "N"))] in
   let zero = K.Rsym (K.TConst ("zero", []), K.Rnil) in
   let succ a = K.Rsym (K.TConst ("succ", []), K.Rcons (a, K.Rnil)) in
   let pp a = K.Rvar (0, K.Rcons (a, K.Rnil)) in
   let d concl = { K.dt_name = "loc"; dt_arity = 0; dt_guards = [];
                   dt_ctx = [K.SSpec ([K.SSpec ([], K.SB "N")], K.SOO)];
                   dt_hyps = []; dt_lprems = [("base", { K.tp_ext = []; tp_hyps = []; tp_goal = pp zero })];
                   dt_concl = concl; dt_proof = K.Prule (("base", []), K.Rnil, K.Pnil) } in
   let rt = K.intuitionistic_prelude in
   let ro = K.rules_of (K.Fin 2) (K.Fin 1) tbl K.conv_prelude rt [] in
   let ok c = K.entry_ok (K.Fin 2) (K.Fin 1) tbl K.conv_prelude ro (d c) in
   if ok (pp zero) && not (ok (pp (succ zero))) then print_endline "ok   noyau : prémisse locale"
   else (incr failures; print_endline "ÉCHEC noyau : prémisse locale"));
  (* génération Rocq (phase 7) : les fichiers versionnés du corpus sont à jour *)
  (match Project.load ["../corpus"] with
   | p ->
       let d = tmpdir () in
       let ws = Rocq.generate ~dir:d ~sf:"../../../theories" p in
       let read f = In_channel.with_open_bin f In_channel.input_all in
       let stale = List.filter (fun w ->
           let ref_ = Filename.concat "../corpus/rocq" w in
           not (Sys.file_exists ref_) || read ref_ <> read (Filename.concat d w)) ("_CoqProject" :: ws) in
       if stale = [] then Printf.printf "ok   rocq : %d fichiers générés à jour\n" (List.length ws)
       else (incr failures;
             Printf.printf "ÉCHEC rocq : %s à régénérer (corpus/rocq/build.sh)\n" (String.concat ", " stale))
   | exception Loc.Error (_, m) -> incr failures; print_endline m);
  (* les noms Rocq des théorèmes *)
  if Rocq.thm_ident "fun" = "fun_" && Rocq.thm_ident "pr" = "pr_" && Rocq.thm_ident "add_zero" = "add_zero"
  then print_endline "ok   rocq : noms réservés"
  else (incr failures; print_endline "ÉCHEC rocq : noms réservés");
  (* le noyau revérifie : une preuve altérée est refusée *)
  (match Project.load ["../corpus"] with
   | p ->
       (match Hashtbl.find p.Project.infos "ArithBase" with
        | Project.IFormal f ->
            let (tbl, ct, rt) = Project.formal_tables f in
            let older = List.filter_map (fun (x, e) ->
                if x = "zero_add" then None else Some e) f.Project.fi_dentries in
            let d = K.dentry_t (List.assoc "zero_add" f.Project.fi_dentries) in
            let ro = K.rules_of (K.Fin 2) (K.Fin 1) tbl ct rt (List.rev older) in
            let ok d = K.entry_ok (K.Fin 2) (K.Fin 1) tbl ct ro d in
            let bad = { d with K.dt_proof = K.Prule (("eq_refl", [K.SB "N"]),
                                                     K.Rcons (K.Rsym (K.TConst ("zero", []), K.Rnil), K.Rnil),
                                                     K.Pnil) } in
            if ok d && not (ok bad) then print_endline "ok   noyau : preuve altérée refusée"
            else (incr failures; print_endline "ÉCHEC noyau : preuve altérée")
        | _ -> incr failures)
   | exception Loc.Error (_, m) -> incr failures; print_endline m);
  (* le noyau refuse ce que le front-end refuse *)
  let tbl = [] in
  if K.kform_ok (K.Fin 2) (K.Fin 1) tbl [] [] (K.Rsym (K.TConst ("zero", []), K.Rnil)) then begin
    incr failures; print_endline "ÉCHEC noyau : symbole inconnu accepté" end
  else print_endline "ok   noyau : symbole inconnu refusé";
  if !failures > 0 then (Printf.printf "%d échec(s)\n" !failures; exit 1)
  else print_endline "tous les tests passent"

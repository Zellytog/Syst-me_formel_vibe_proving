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
  expect_ok "sucre, ordre minimal" [arith; ha ""; formal (thm "forall f : N -> N, ~ (f zero = zero) <-> True")]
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
     formal "theorem u : a(zero) = b(zero)\nproof t qed\ntheorem t : zero = zero\nproof eq_refl{N}[zero] qed\n"]
    (fun _ -> true);
  expect_ok "définition paramétrée"
    [arith; ha "def iter{s} (z : s) (f : [s] -> s) (n : N) : s := rec{s}(z, k r. f(r), n) where data s\n";
     formal (thm "iter{N}(zero, x. succ(x), zero) = zero")] (fun _ -> true);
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
  (* le noyau refuse ce que le front-end refuse *)
  let tbl = [] in
  if K.kform_ok (K.Fin 2) (K.Fin 1) tbl [] [] (K.Rsym (K.TConst ("zero", []), K.Rnil)) then begin
    incr failures; print_endline "ÉCHEC noyau : symbole inconnu accepté" end
  else print_endline "ok   noyau : symbole inconnu refusé";
  if !failures > 0 then (Printf.printf "%d échec(s)\n" !failures; exit 1)
  else print_endline "tous les tests passent"

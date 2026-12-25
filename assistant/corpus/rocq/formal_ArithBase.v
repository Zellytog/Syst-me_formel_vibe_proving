(** Généré par sfc à partir de arith_base.formal : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_HA.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Fichier formal ArithBase, sur HA *)

(** définition double : un symbole et sa conversion δ *)
Definition ArithBase__s_double : sdecl :=
  {| sd_name := "double";
     sd_arity := 0;
     sd_guards := [];
     sd_spec := SSpec [sι (sB "N")] (sB "N") |}.

Definition ArithBase__c_double : ctemplate :=
  {| ct_name := "double";
     ct_arity := 0;
     ct_guards := [];
     ct_ctx := [sι (sB "N")];
     ct_lhs := sc "double" [v 0];
     ct_rhs := sc "add" [v 0; v 0] |}.

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition ArithBase__table : table :=
  (HA__table ++ [ArithBase__s_double])%list.

Definition ArithBase__convs : ctable :=
  (HA__convs ++ [ArithBase__c_double])%list.

(** théorème add_zero : forall n : N, add(n, zero) = n
    ordre minimal (1,1) ; preuve de 3 nœud(s) *)
Definition ArithBase__t_add_zero : dtemplate :=
  {| dt_name := "add_zero";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N") (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0));
     dt_proof := pr ("all_I", [sB "N"]) [teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0)]
                   [ pconv
                       (cc_sym
                          (ccong
                             [ cc_trans (scp "rec" [sB "N"] [v 0; sc "succ" [v 1]; sc "zero" []])
                                 (crule ("add", []) [v 0; sc "zero" []] true)
                                 (crule ("rec_zero", [sB "N"]) [v 0; sc "succ" [v 1]] true);
                               cc_refl ]))
                       (teq (sB "N") (v 0) (v 0))
                       (pr ("eq_refl", [sB "N"]) [v 0] []) ] |}.

(** théorème add_succ : forall m : N, forall n : N, add(m, succ(n)) = succ(add(m, n))
    ordre minimal (1,1) ; preuve de 4 nœud(s) *)
Definition ArithBase__t_add_succ : dtemplate :=
  {| dt_name := "add_succ";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (tall (sB "N")
                      (teq (sB "N") (sc "add" [v 1; sc "succ" [v 0]])
                         (sc "succ" [sc "add" [v 1; v 0]])));
     dt_proof := pr ("all_I", [sB "N"])
                   [ tall (sB "N")
                       (teq (sB "N") (sc "add" [v 1; sc "succ" [v 0]])
                          (sc "succ" [sc "add" [v 1; v 0]])) ]
                   [ pr ("all_I", [sB "N"])
                       [ teq (sB "N") (sc "add" [v 1; sc "succ" [v 0]])
                           (sc "succ" [sc "add" [v 1; v 0]]) ]
                       [ pconv
                           (cc_trans
                              (teq (sB "N")
                                 (sc "succ" [scp "rec" [sB "N"] [v 1; sc "succ" [v 1]; v 0]])
                                 (sc "succ" [scp "rec" [sB "N"] [v 1; sc "succ" [v 1]; v 0]]))
                              (ccong
                                 [ ccong [crule ("add", []) [v 1; v 0] true];
                                   ccong [crule ("add", []) [v 1; v 0] true] ])
                              (cc_sym
                                 (ccong
                                    [ cc_trans
                                        (scp "rec" [sB "N"] [v 1; sc "succ" [v 1]; sc "succ" [v 0]])
                                        (crule ("add", []) [v 1; sc "succ" [v 0]] true)
                                        (crule ("rec_succ", [sB "N"]) [v 1; sc "succ" [v 1]; v 0]
                                           true);
                                      ccong [crule ("add", []) [v 1; v 0] true] ])))
                           (teq (sB "N") (sc "succ" [sc "add" [v 1; v 0]])
                              (sc "succ" [sc "add" [v 1; v 0]]))
                           (pr ("eq_refl", [sB "N"]) [sc "succ" [sc "add" [v 1; v 0]]] []) ] ] |}.

(** théorème zero_add : forall n : N, add(zero, n) = n
    ordre minimal (1,1) ; preuve de 8 nœud(s) *)
Definition ArithBase__t_zero_add : dtemplate :=
  {| dt_name := "zero_add";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0));
     dt_proof := pr ("all_I", [sB "N"]) [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0)]
                   [ pr ("induction", []) [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); v 0]
                       [ pconv
                           (cc_sym
                              (ccong
                                 [ cc_trans
                                     (scp "rec" [sB "N"]
                                        [sc "zero" []; sc "succ" [v 1]; sc "zero" []])
                                     (crule ("add", []) [sc "zero" []; sc "zero" []] true)
                                     (crule ("rec_zero", [sB "N"]) [sc "zero" []; sc "succ" [v 1]]
                                        true);
                                   cc_refl ]))
                           (teq (sB "N") (sc "zero" []) (sc "zero" []))
                           (pr ("eq_refl", [sB "N"]) [sc "zero" []] []);
                         pconv
                           (cc_trans
                              (teq (sB "N")
                                 (sc "succ"
                                    [scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 0]])
                                 (sc "succ" [v 0]))
                              (ccong [ccong [crule ("add", []) [sc "zero" []; v 0] true]; cc_refl])
                              (cc_sym
                                 (ccong
                                    [ cc_trans
                                        (scp "rec" [sB "N"]
                                           [sc "zero" []; sc "succ" [v 1]; sc "succ" [v 0]])
                                        (crule ("add", []) [sc "zero" []; sc "succ" [v 0]] true)
                                        (crule ("rec_succ", [sB "N"])
                                           [sc "zero" []; sc "succ" [v 1]; v 0]
                                           true);
                                      cc_refl ])))
                           (teq (sB "N") (sc "succ" [sc "add" [sc "zero" []; v 0]])
                              (sc "succ" [v 0]))
                           (pr ("eq_subst", [sB "N"])
                              [ teq (sB "N") (sc "succ" [sc "add" [sc "zero" []; v 1]])
                                  (sc "succ" [v 0]);
                                sc "add" [sc "zero" []; v 0];
                                v 0 ]
                              [ pax 0;
                                pr ("eq_refl", [sB "N"]) [sc "succ" [sc "add" [sc "zero" []; v 0]]]
                                  [] ]) ] ] |}.

(** théorème succ_cong (a b : N) : h : a = b |- succ(a) = succ(b)
    ordre minimal (1,1) ; preuve de 3 nœud(s) *)
Definition ArithBase__t_succ_cong : dtemplate :=
  {| dt_name := "succ_cong";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι (sB "N"); sι (sB "N")];
     dt_hyps := [teq (sB "N") (v 0) (v 1)];
     dt_lprems := [];
     dt_concl := teq (sB "N") (sc "succ" [v 0]) (sc "succ" [v 1]);
     dt_proof := pr ("eq_subst", [sB "N"])
                   [teq (sB "N") (sc "succ" [v 1]) (sc "succ" [v 0]); v 0; v 1]
                   [pax 0; pr ("eq_refl", [sB "N"]) [sc "succ" [v 0]] []] |}.

(** théorème succ_add : forall m : N, forall n : N, add(succ(m), n) = succ(add(m, n))
    ordre minimal (1,1) ; preuve de 8 nœud(s) *)
Definition ArithBase__t_succ_add : dtemplate :=
  {| dt_name := "succ_add";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (tall (sB "N")
                      (teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0])
                         (sc "succ" [sc "add" [v 1; v 0]])));
     dt_proof := pr ("all_I", [sB "N"])
                   [ tall (sB "N")
                       (teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0])
                          (sc "succ" [sc "add" [v 1; v 0]])) ]
                   [ pr ("all_I", [sB "N"])
                       [ teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0])
                           (sc "succ" [sc "add" [v 1; v 0]]) ]
                       [ pr ("induction", [])
                           [ teq (sB "N") (sc "add" [sc "succ" [v 2]; v 0])
                               (sc "succ" [sc "add" [v 2; v 0]]);
                             v 0 ]
                           [ pconv
                               (cc_sym
                                  (ccong
                                     [ cc_trans
                                         (scp "rec" [sB "N"]
                                            [sc "succ" [v 1]; sc "succ" [v 1]; sc "zero" []])
                                         (crule ("add", []) [sc "succ" [v 1]; sc "zero" []] true)
                                         (crule ("rec_zero", [sB "N"])
                                            [sc "succ" [v 1]; sc "succ" [v 1]]
                                            true);
                                       ccong
                                         [ cc_trans
                                             (scp "rec" [sB "N"]
                                                [v 1; sc "succ" [v 1]; sc "zero" []])
                                             (crule ("add", []) [v 1; sc "zero" []] true)
                                             (crule ("rec_zero", [sB "N"]) [v 1; sc "succ" [v 1]]
                                                true) ] ]))
                               (teq (sB "N") (sc "succ" [v 1]) (sc "succ" [v 1]))
                               (pr ("eq_refl", [sB "N"]) [sc "succ" [v 1]] []);
                             pconv
                               (cc_trans
                                  (teq (sB "N")
                                     (sc "succ"
                                        [scp "rec" [sB "N"] [sc "succ" [v 2]; sc "succ" [v 1]; v 0]])
                                     (sc "succ"
                                        [sc "succ" [scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 0]]]))
                                  (ccong
                                     [ ccong [crule ("add", []) [sc "succ" [v 2]; v 0] true];
                                       ccong [ccong [crule ("add", []) [v 2; v 0] true]] ])
                                  (cc_sym
                                     (ccong
                                        [ cc_trans
                                            (scp "rec" [sB "N"]
                                               [sc "succ" [v 2]; sc "succ" [v 1]; sc "succ" [v 0]])
                                            (crule ("add", []) [sc "succ" [v 2]; sc "succ" [v 0]]
                                               true)
                                            (crule ("rec_succ", [sB "N"])
                                               [sc "succ" [v 2]; sc "succ" [v 1]; v 0]
                                               true);
                                          ccong
                                            [ cc_trans
                                                (scp "rec" [sB "N"]
                                                   [v 2; sc "succ" [v 1]; sc "succ" [v 0]])
                                                (crule ("add", []) [v 2; sc "succ" [v 0]] true)
                                                (crule ("rec_succ", [sB "N"])
                                                   [v 2; sc "succ" [v 1]; v 0]
                                                   true) ] ])))
                               (teq (sB "N") (sc "succ" [sc "add" [sc "succ" [v 2]; v 0]])
                                  (sc "succ" [sc "succ" [sc "add" [v 2; v 0]]]))
                               (pr ("succ_cong", [])
                                  [sc "add" [sc "succ" [v 2]; v 0]; sc "succ" [sc "add" [v 2; v 0]]]
                                  [pax 0]) ] ] ] |}.

(** théorème succ_is_function : exists f : N -> N, forall n : N, f n = succ(n)
    ordre minimal (2,1) ; preuve de 4 nœud(s) *)
Definition ArithBase__t_succ_is_function : dtemplate :=
  {| dt_name := "succ_is_function";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tex (sArr (sB "N") (sB "N"))
                   (tall (sB "N")
                      (teq (sB "N") (tapp (sB "N") (sB "N") (v 1) (v 0)) (sc "succ" [v 0])));
     dt_proof := pr ("ex_I", [sArr (sB "N") (sB "N")])
                   [ tall (sB "N")
                       (teq (sB "N") (tapp (sB "N") (sB "N") (v 1) (v 0)) (sc "succ" [v 0]));
                     tlam (sB "N") (sB "N") (sc "succ" [v 0]) ]
                   [ pconv
                       (cc_sym
                          (ccong
                             [ ccong
                                 [ crule ("beta", [sB "N"; sB "N"]) [sc "succ" [v 0]; v 0] true;
                                   cc_refl ] ]))
                       (tall (sB "N") (teq (sB "N") (sc "succ" [v 0]) (sc "succ" [v 0])))
                       (pr ("all_I", [sB "N"]) [teq (sB "N") (sc "succ" [v 0]) (sc "succ" [v 0])]
                          [pr ("eq_refl", [sB "N"]) [sc "succ" [v 0]] []]) ] |}.

(** théorème double_succ : forall n : N, double(succ(n)) = succ(add(succ(n), n))
    ordre minimal (1,1) ; preuve de 3 nœud(s) *)
Definition ArithBase__t_double_succ : dtemplate :=
  {| dt_name := "double_succ";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (teq (sB "N") (sc "double" [sc "succ" [v 0]])
                      (sc "succ" [sc "add" [sc "succ" [v 0]; v 0]]));
     dt_proof := pr ("all_I", [sB "N"])
                   [ teq (sB "N") (sc "double" [sc "succ" [v 0]])
                       (sc "succ" [sc "add" [sc "succ" [v 0]; v 0]]) ]
                   [ pconv
                       (cc_trans
                          (teq (sB "N")
                             (sc "succ" [scp "rec" [sB "N"] [sc "succ" [v 0]; sc "succ" [v 1]; v 0]])
                             (sc "succ" [scp "rec" [sB "N"] [sc "succ" [v 0]; sc "succ" [v 1]; v 0]]))
                          (ccong
                             [ ccong [crule ("add", []) [sc "succ" [v 0]; v 0] true];
                               ccong [crule ("add", []) [sc "succ" [v 0]; v 0] true] ])
                          (cc_sym
                             (ccong
                                [ cc_trans (sc "add" [sc "succ" [v 0]; sc "succ" [v 0]])
                                    (crule ("double", []) [sc "succ" [v 0]] true)
                                    (cc_trans
                                       (scp "rec" [sB "N"]
                                          [sc "succ" [v 0]; sc "succ" [v 1]; sc "succ" [v 0]])
                                       (crule ("add", []) [sc "succ" [v 0]; sc "succ" [v 0]] true)
                                       (crule ("rec_succ", [sB "N"])
                                          [sc "succ" [v 0]; sc "succ" [v 1]; v 0]
                                          true));
                                  ccong [crule ("add", []) [sc "succ" [v 0]; v 0] true] ])))
                       (teq (sB "N") (sc "succ" [sc "add" [sc "succ" [v 0]; v 0]])
                          (sc "succ" [sc "add" [sc "succ" [v 0]; v 0]]))
                       (pr ("eq_refl", [sB "N"]) [sc "succ" [sc "add" [sc "succ" [v 0]; v 0]]] []) ] |}.

(** théorème eq_sym{s} (a b : s) : h : a = b |- b = a
    ordre minimal (0,1) ; preuve de 3 nœud(s) ; paramétré par des sortes : revérifié à chaque instance *)
Definition ArithBase__t_eq_sym : dtemplate :=
  {| dt_name := "eq_sym";
     dt_arity := 1;
     dt_guards := [gQuant (sV 0)];
     dt_ctx := [sι (sV 0); sι (sV 0)];
     dt_hyps := [teq (sV 0) (v 0) (v 1)];
     dt_lprems := [];
     dt_concl := teq (sV 0) (v 1) (v 0);
     dt_proof := pr ("eq_subst", [sV 0]) [teq (sV 0) (v 0) (v 1); v 0; v 1]
                   [pax 0; pr ("eq_refl", [sV 0]) [v 0] []] |}.

(** théorème eq_trans{s} (a b c : s) : h : a = b, h2 : b = c |- a = c
    ordre minimal (0,1) ; preuve de 3 nœud(s) ; paramétré par des sortes : revérifié à chaque instance *)
Definition ArithBase__t_eq_trans : dtemplate :=
  {| dt_name := "eq_trans";
     dt_arity := 1;
     dt_guards := [gQuant (sV 0)];
     dt_ctx := [sι (sV 0); sι (sV 0); sι (sV 0)];
     dt_hyps := [teq (sV 0) (v 0) (v 1); teq (sV 0) (v 1) (v 2)];
     dt_lprems := [];
     dt_concl := teq (sV 0) (v 0) (v 2);
     dt_proof := pr ("eq_subst", [sV 0]) [teq (sV 0) (v 1) (v 0); v 1; v 2] [pax 1; pax 0] |}.

(** théorème add_comm : forall m : N, forall n : N, add(m, n) = add(n, m)
    ordre minimal (1,1) ; preuve de 15 nœud(s) *)
Definition ArithBase__t_add_comm : dtemplate :=
  {| dt_name := "add_comm";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (tall (sB "N") (teq (sB "N") (sc "add" [v 1; v 0]) (sc "add" [v 0; v 1])));
     dt_proof := pr ("all_I", [sB "N"])
                   [tall (sB "N") (teq (sB "N") (sc "add" [v 1; v 0]) (sc "add" [v 0; v 1]))]
                   [ pr ("all_I", [sB "N"])
                       [teq (sB "N") (sc "add" [v 1; v 0]) (sc "add" [v 0; v 1])]
                       [ pr ("induction", [])
                           [teq (sB "N") (sc "add" [v 2; v 0]) (sc "add" [v 0; v 2]); v 0]
                           [ pconv
                               (cc_trans
                                  (teq (sB "N") (v 1)
                                     (scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 1]))
                                  (ccong [cc_refl; crule ("add", []) [sc "zero" []; v 1] true])
                                  (cc_sym
                                     (ccong
                                        [ cc_trans
                                            (scp "rec" [sB "N"] [v 1; sc "succ" [v 1]; sc "zero" []])
                                            (crule ("add", []) [v 1; sc "zero" []] true)
                                            (crule ("rec_zero", [sB "N"]) [v 1; sc "succ" [v 1]]
                                               true);
                                          crule ("add", []) [sc "zero" []; v 1] true ])))
                               (teq (sB "N") (v 1) (sc "add" [sc "zero" []; v 1]))
                               (pr ("eq_sym", [sB "N"]) [sc "add" [sc "zero" []; v 1]; v 1]
                                  [ pr ("all_E", [sB "N"])
                                      [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); v 1]
                                      [pr ("zero_add", []) [] []] ]);
                             pconv
                               (cc_trans
                                  (teq (sB "N")
                                     (sc "succ" [scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 0]])
                                     (scp "rec" [sB "N"] [sc "succ" [v 0]; sc "succ" [v 1]; v 2]))
                                  (ccong
                                     [ ccong [crule ("add", []) [v 2; v 0] true];
                                       crule ("add", []) [sc "succ" [v 0]; v 2] true ])
                                  (cc_sym
                                     (ccong
                                        [ cc_trans
                                            (scp "rec" [sB "N"]
                                               [v 2; sc "succ" [v 1]; sc "succ" [v 0]])
                                            (crule ("add", []) [v 2; sc "succ" [v 0]] true)
                                            (crule ("rec_succ", [sB "N"])
                                               [v 2; sc "succ" [v 1]; v 0]
                                               true);
                                          crule ("add", []) [sc "succ" [v 0]; v 2] true ])))
                               (teq (sB "N") (sc "succ" [sc "add" [v 2; v 0]])
                                  (sc "add" [sc "succ" [v 0]; v 2]))
                               (pr ("eq_trans", [sB "N"])
                                  [ sc "succ" [sc "add" [v 2; v 0]];
                                    sc "succ" [sc "add" [v 0; v 2]];
                                    sc "add" [sc "succ" [v 0]; v 2] ]
                                  [ pr ("succ_cong", []) [sc "add" [v 2; v 0]; sc "add" [v 0; v 2]]
                                      [pax 0];
                                    pr ("eq_sym", [sB "N"])
                                      [ sc "add" [sc "succ" [v 0]; v 2];
                                        sc "succ" [sc "add" [v 0; v 2]] ]
                                      [ pr ("all_E", [sB "N"])
                                          [ teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0])
                                              (sc "succ" [sc "add" [v 1; v 0]]);
                                            v 2 ]
                                          [ pr ("all_E", [sB "N"])
                                              [ tall (sB "N")
                                                  (teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0])
                                                     (sc "succ" [sc "add" [v 1; v 0]]));
                                                v 0 ]
                                              [pr ("succ_add", []) [] []] ] ] ]) ] ] ] |}.

(** théorème add_assoc : forall a : N, forall b : N, forall c : N, add(add(a, b), c) = add(a, add(b, c))
    ordre minimal (1,1) ; preuve de 9 nœud(s) *)
Definition ArithBase__t_add_assoc : dtemplate :=
  {| dt_name := "add_assoc";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (tall (sB "N")
                      (tall (sB "N")
                         (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0])
                            (sc "add" [v 2; sc "add" [v 1; v 0]]))));
     dt_proof := pr ("all_I", [sB "N"])
                   [ tall (sB "N")
                       (tall (sB "N")
                          (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0])
                             (sc "add" [v 2; sc "add" [v 1; v 0]]))) ]
                   [ pr ("all_I", [sB "N"])
                       [ tall (sB "N")
                           (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0])
                              (sc "add" [v 2; sc "add" [v 1; v 0]])) ]
                       [ pr ("all_I", [sB "N"])
                           [ teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0])
                               (sc "add" [v 2; sc "add" [v 1; v 0]]) ]
                           [ pr ("induction", [])
                               [ teq (sB "N") (sc "add" [sc "add" [v 3; v 2]; v 0])
                                   (sc "add" [v 3; sc "add" [v 2; v 0]]);
                                 v 0 ]
                               [ pconv
                                   (cc_trans
                                      (teq (sB "N") (scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1])
                                         (scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1]))
                                      (ccong
                                         [ cc_trans
                                             (sc "add"
                                                [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                  sc "zero" [] ])
                                             (ccong [crule ("add", []) [v 2; v 1] true; cc_refl])
                                             (cc_trans
                                                (scp "rec" [sB "N"]
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "succ" [v 1];
                                                     sc "zero" [] ])
                                                (crule ("add", [])
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "zero" [] ]
                                                   true)
                                                (crule ("rec_zero", [sB "N"])
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "succ" [v 1] ]
                                                   true));
                                           cc_trans
                                             (sc "add"
                                                [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                  sc "zero" [] ])
                                             (ccong [crule ("add", []) [v 2; v 1] true; cc_refl])
                                             (cc_trans
                                                (scp "rec" [sB "N"]
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "succ" [v 1];
                                                     sc "zero" [] ])
                                                (crule ("add", [])
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "zero" [] ]
                                                   true)
                                                (crule ("rec_zero", [sB "N"])
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "succ" [v 1] ]
                                                   true)) ])
                                      (cc_sym
                                         (ccong
                                            [ cc_trans
                                                (sc "add"
                                                   [ scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 1];
                                                     sc "zero" [] ])
                                                (ccong [crule ("add", []) [v 2; v 1] true; cc_refl])
                                                (cc_trans
                                                   (scp "rec" [sB "N"]
                                                      [ scp "rec" [sB "N"]
                                                          [v 2; sc "succ" [v 1]; v 1];
                                                        sc "succ" [v 1];
                                                        sc "zero" [] ])
                                                   (crule ("add", [])
                                                      [ scp "rec" [sB "N"]
                                                          [v 2; sc "succ" [v 1]; v 1];
                                                        sc "zero" [] ]
                                                      true)
                                                   (crule ("rec_zero", [sB "N"])
                                                      [ scp "rec" [sB "N"]
                                                          [v 2; sc "succ" [v 1]; v 1];
                                                        sc "succ" [v 1] ]
                                                      true));
                                              cc_trans (sc "add" [v 2; v 1])
                                                (ccong
                                                   [ cc_refl;
                                                     cc_trans
                                                       (scp "rec" [sB "N"]
                                                          [v 1; sc "succ" [v 1]; sc "zero" []])
                                                       (crule ("add", []) [v 1; sc "zero" []] true)
                                                       (crule ("rec_zero", [sB "N"])
                                                          [v 1; sc "succ" [v 1]]
                                                          true) ])
                                                (crule ("add", []) [v 2; v 1] true) ])))
                                   (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; sc "zero" []])
                                      (sc "add" [sc "add" [v 2; v 1]; sc "zero" []]))
                                   (pr ("eq_refl", [sB "N"])
                                      [sc "add" [sc "add" [v 2; v 1]; sc "zero" []]]
                                      []);
                                 pconv
                                   (cc_trans
                                      (teq (sB "N")
                                         (sc "succ"
                                            [ scp "rec" [sB "N"]
                                                [ scp "rec" [sB "N"] [v 3; sc "succ" [v 1]; v 2];
                                                  sc "succ" [v 1];
                                                  v 0 ] ])
                                         (sc "succ"
                                            [ scp "rec" [sB "N"]
                                                [ v 3;
                                                  sc "succ" [v 1];
                                                  scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 0] ] ]))
                                      (ccong
                                         [ ccong
                                             [ cc_trans
                                                 (sc "add"
                                                    [ scp "rec" [sB "N"] [v 3; sc "succ" [v 1]; v 2];
                                                      v 0 ])
                                                 (ccong [crule ("add", []) [v 3; v 2] true; cc_refl])
                                                 (crule ("add", [])
                                                    [ scp "rec" [sB "N"] [v 3; sc "succ" [v 1]; v 2];
                                                      v 0 ]
                                                    true) ];
                                           ccong
                                             [ cc_trans
                                                 (sc "add"
                                                    [ v 3;
                                                      scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 0] ])
                                                 (ccong [cc_refl; crule ("add", []) [v 2; v 0] true])
                                                 (crule ("add", [])
                                                    [ v 3;
                                                      scp "rec" [sB "N"] [v 2; sc "succ" [v 1]; v 0] ]
                                                    true) ] ])
                                      (cc_sym
                                         (ccong
                                            [ cc_trans
                                                (sc "add"
                                                   [ scp "rec" [sB "N"] [v 3; sc "succ" [v 1]; v 2];
                                                     sc "succ" [v 0] ])
                                                (ccong [crule ("add", []) [v 3; v 2] true; cc_refl])
                                                (cc_trans
                                                   (scp "rec" [sB "N"]
                                                      [ scp "rec" [sB "N"]
                                                          [v 3; sc "succ" [v 1]; v 2];
                                                        sc "succ" [v 1];
                                                        sc "succ" [v 0] ])
                                                   (crule ("add", [])
                                                      [ scp "rec" [sB "N"]
                                                          [v 3; sc "succ" [v 1]; v 2];
                                                        sc "succ" [v 0] ]
                                                      true)
                                                   (crule ("rec_succ", [sB "N"])
                                                      [ scp "rec" [sB "N"]
                                                          [v 3; sc "succ" [v 1]; v 2];
                                                        sc "succ" [v 1];
                                                        v 0 ]
                                                      true));
                                              cc_trans
                                                (sc "add"
                                                   [ v 3;
                                                     sc "succ"
                                                       [ scp "rec" [sB "N"]
                                                           [v 2; sc "succ" [v 1]; v 0] ] ])
                                                (ccong
                                                   [ cc_refl;
                                                     cc_trans
                                                       (scp "rec" [sB "N"]
                                                          [v 2; sc "succ" [v 1]; sc "succ" [v 0]])
                                                       (crule ("add", []) [v 2; sc "succ" [v 0]]
                                                          true)
                                                       (crule ("rec_succ", [sB "N"])
                                                          [v 2; sc "succ" [v 1]; v 0]
                                                          true) ])
                                                (cc_trans
                                                   (scp "rec" [sB "N"]
                                                      [ v 3;
                                                        sc "succ" [v 1];
                                                        sc "succ"
                                                          [ scp "rec" [sB "N"]
                                                              [v 2; sc "succ" [v 1]; v 0] ] ])
                                                   (crule ("add", [])
                                                      [ v 3;
                                                        sc "succ"
                                                          [ scp "rec" [sB "N"]
                                                              [v 2; sc "succ" [v 1]; v 0] ] ]
                                                      true)
                                                   (crule ("rec_succ", [sB "N"])
                                                      [ v 3;
                                                        sc "succ" [v 1];
                                                        scp "rec" [sB "N"]
                                                          [v 2; sc "succ" [v 1]; v 0] ]
                                                      true)) ])))
                                   (teq (sB "N") (sc "succ" [sc "add" [sc "add" [v 3; v 2]; v 0]])
                                      (sc "succ" [sc "add" [v 3; sc "add" [v 2; v 0]]]))
                                   (pr ("succ_cong", [])
                                      [ sc "add" [sc "add" [v 3; v 2]; v 0];
                                        sc "add" [v 3; sc "add" [v 2; v 0]] ]
                                      [pax 0]) ] ] ] ] |}.

(** théorème zero_mul : forall n : N, mul(zero, n) = zero
    ordre minimal (1,1) ; preuve de 6 nœud(s) *)
Definition ArithBase__t_zero_mul : dtemplate :=
  {| dt_name := "zero_mul";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N") (teq (sB "N") (sc "mul" [sc "zero" []; v 0]) (sc "zero" []));
     dt_proof := pr ("all_I", [sB "N"]) [teq (sB "N") (sc "mul" [sc "zero" []; v 0]) (sc "zero" [])]
                   [ pr ("induction", [])
                       [teq (sB "N") (sc "mul" [sc "zero" []; v 0]) (sc "zero" []); v 0]
                       [ pconv
                           (cc_trans (teq (sB "N") (sc "zero" []) (sc "zero" []))
                              (ccong
                                 [ cc_trans
                                     (scp "rec" [sB "N"]
                                        [sc "zero" []; sc "add" [v 1; sc "zero" []]; sc "zero" []])
                                     (crule ("mul", []) [sc "zero" []; sc "zero" []] true)
                                     (cc_trans
                                        (scp "rec" [sB "N"] [sc "zero" []; v 1; sc "zero" []])
                                        (ccong
                                           [ cc_refl;
                                             cc_trans
                                               (scp "rec" [sB "N"]
                                                  [v 1; sc "succ" [v 1]; sc "zero" []])
                                               (crule ("add", []) [v 1; sc "zero" []] true)
                                               (crule ("rec_zero", [sB "N"]) [v 1; sc "succ" [v 1]]
                                                  true);
                                             cc_refl ])
                                        (crule ("rec_zero", [sB "N"]) [sc "zero" []; v 1] true));
                                   cc_trans
                                     (scp "rec" [sB "N"]
                                        [sc "zero" []; sc "add" [v 1; sc "zero" []]; sc "zero" []])
                                     (crule ("mul", []) [sc "zero" []; sc "zero" []] true)
                                     (cc_trans
                                        (scp "rec" [sB "N"] [sc "zero" []; v 1; sc "zero" []])
                                        (ccong
                                           [ cc_refl;
                                             cc_trans
                                               (scp "rec" [sB "N"]
                                                  [v 1; sc "succ" [v 1]; sc "zero" []])
                                               (crule ("add", []) [v 1; sc "zero" []] true)
                                               (crule ("rec_zero", [sB "N"]) [v 1; sc "succ" [v 1]]
                                                  true);
                                             cc_refl ])
                                        (crule ("rec_zero", [sB "N"]) [sc "zero" []; v 1] true)) ])
                              (cc_sym
                                 (ccong
                                    [ cc_trans
                                        (scp "rec" [sB "N"]
                                           [ sc "zero" [];
                                             sc "add" [v 1; sc "zero" []];
                                             sc "zero" [] ])
                                        (crule ("mul", []) [sc "zero" []; sc "zero" []] true)
                                        (cc_trans
                                           (scp "rec" [sB "N"] [sc "zero" []; v 1; sc "zero" []])
                                           (ccong
                                              [ cc_refl;
                                                cc_trans
                                                  (scp "rec" [sB "N"]
                                                     [v 1; sc "succ" [v 1]; sc "zero" []])
                                                  (crule ("add", []) [v 1; sc "zero" []] true)
                                                  (crule ("rec_zero", [sB "N"])
                                                     [v 1; sc "succ" [v 1]]
                                                     true);
                                                cc_refl ])
                                           (crule ("rec_zero", [sB "N"]) [sc "zero" []; v 1] true));
                                      cc_refl ])))
                           (teq (sB "N") (sc "mul" [sc "zero" []; sc "zero" []])
                              (sc "mul" [sc "zero" []; sc "zero" []]))
                           (pr ("eq_refl", [sB "N"]) [sc "mul" [sc "zero" []; sc "zero" []]] []);
                         pconv
                           (cc_trans
                              (teq (sB "N") (scp "rec" [sB "N"] [sc "zero" []; v 1; v 0])
                                 (sc "zero" []))
                              (ccong
                                 [ cc_trans
                                     (scp "rec" [sB "N"]
                                        [sc "zero" []; sc "add" [v 1; sc "zero" []]; v 0])
                                     (crule ("mul", []) [sc "zero" []; v 0] true)
                                     (ccong
                                        [ cc_refl;
                                          cc_trans
                                            (scp "rec" [sB "N"] [v 1; sc "succ" [v 1]; sc "zero" []])
                                            (crule ("add", []) [v 1; sc "zero" []] true)
                                            (crule ("rec_zero", [sB "N"]) [v 1; sc "succ" [v 1]]
                                               true);
                                          cc_refl ]);
                                   cc_refl ])
                              (cc_sym
                                 (ccong
                                    [ cc_trans
                                        (scp "rec" [sB "N"]
                                           [ sc "zero" [];
                                             sc "add" [v 1; sc "zero" []];
                                             sc "succ" [v 0] ])
                                        (crule ("mul", []) [sc "zero" []; sc "succ" [v 0]] true)
                                        (cc_trans
                                           (scp "rec" [sB "N"] [sc "zero" []; v 1; sc "succ" [v 0]])
                                           (ccong
                                              [ cc_refl;
                                                cc_trans
                                                  (scp "rec" [sB "N"]
                                                     [v 1; sc "succ" [v 1]; sc "zero" []])
                                                  (crule ("add", []) [v 1; sc "zero" []] true)
                                                  (crule ("rec_zero", [sB "N"])
                                                     [v 1; sc "succ" [v 1]]
                                                     true);
                                                cc_refl ])
                                           (crule ("rec_succ", [sB "N"]) [sc "zero" []; v 1; v 0]
                                              true));
                                      cc_refl ])))
                           (teq (sB "N") (sc "mul" [sc "zero" []; v 0]) (sc "zero" []))
                           (pax 0) ] ] |}.

(** règle dérivée (prémisses locales) ind_all (P : [N] -> O) : base ; step ==> forall n : N, P(n)
    ordre minimal (1,1) ; preuve de 5 nœud(s) *)
Definition ArithBase__t_ind_all : dtemplate :=
  {| dt_name := "ind_all";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [SSpec [sι (sB "N")] sOO];
     dt_hyps := [];
     dt_lprems := [ pair "base" {| tp_ext := []; tp_hyps := []; tp_goal := var 0 [sc "zero" []] |};
                    pair "step"
                      {| tp_ext := [sι (sB "N")];
                         tp_hyps := [var 1 [v 0]];
                         tp_goal := var 1 [sc "succ" [v 0]] |} ];
     dt_concl := tall (sB "N") (var 1 [v 0]);
     dt_proof := pr ("all_I", [sB "N"]) [var 1 [v 0]]
                   [ pr ("induction", []) [var 2 [v 0]; v 0]
                       [pr ("base", []) [] []; pr ("step", []) [v 0] [pax 0]] ] |}.

(** théorème zero_add_bis : forall n : N, add(zero, n) = n
    ordre minimal (1,1) ; preuve de 6 nœud(s) *)
Definition ArithBase__t_zero_add_bis : dtemplate :=
  {| dt_name := "zero_add_bis";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0));
     dt_proof := pr ("ind_all", []) [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0)]
                   [ pconv
                       (cc_sym
                          (ccong
                             [ cc_trans
                                 (scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; sc "zero" []])
                                 (crule ("add", []) [sc "zero" []; sc "zero" []] true)
                                 (crule ("rec_zero", [sB "N"]) [sc "zero" []; sc "succ" [v 1]] true);
                               cc_refl ]))
                       (teq (sB "N") (sc "zero" []) (sc "zero" []))
                       (pr ("eq_refl", [sB "N"]) [sc "zero" []] []);
                     pconv
                       (cc_trans
                          (teq (sB "N")
                             (sc "succ" [scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 0]])
                             (sc "succ" [v 0]))
                          (ccong [ccong [crule ("add", []) [sc "zero" []; v 0] true]; cc_refl])
                          (cc_sym
                             (ccong
                                [ cc_trans
                                    (scp "rec" [sB "N"]
                                       [sc "zero" []; sc "succ" [v 1]; sc "succ" [v 0]])
                                    (crule ("add", []) [sc "zero" []; sc "succ" [v 0]] true)
                                    (crule ("rec_succ", [sB "N"])
                                       [sc "zero" []; sc "succ" [v 1]; v 0]
                                       true);
                                  cc_refl ])))
                       (teq (sB "N") (sc "succ" [sc "add" [sc "zero" []; v 0]]) (sc "succ" [v 0]))
                       (pr ("succ_cong", []) [sc "add" [sc "zero" []; v 0]; v 0] [pax 0]) ] |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition ArithBase__derived : dtable :=
  [ dchecked ArithBase__t_zero_add_bis;
    dchecked ArithBase__t_ind_all;
    dchecked ArithBase__t_zero_mul;
    dchecked ArithBase__t_add_assoc;
    dchecked ArithBase__t_add_comm;
    dlazy ArithBase__t_eq_trans;
    dlazy ArithBase__t_eq_sym;
    dchecked ArithBase__t_double_succ;
    dchecked ArithBase__t_succ_is_function;
    dchecked ArithBase__t_succ_add;
    dchecked ArithBase__t_succ_cong;
    dchecked ArithBase__t_zero_add;
    dchecked ArithBase__t_add_succ;
    dchecked ArithBase__t_add_zero ].

(** Validité : chaque théorème sans paramètre de sorte est vérifié ici, une fois. *)
Lemma ArithBase__valid : valid HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition ArithBase__provable := tprovable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules.

(** add_zero : forall n : N, add(n, zero) = n *)
Theorem add_zero :
  ArithBase__provable [] [] (tall (sB "N") (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 13 ArithBase__t_add_zero ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** add_succ : forall m : N, forall n : N, add(m, succ(n)) = succ(add(m, n)) *)
Theorem add_succ :
  ArithBase__provable [] []
    (tall (sB "N")
       (tall (sB "N")
          (teq (sB "N") (sc "add" [v 1; sc "succ" [v 0]]) (sc "succ" [sc "add" [v 1; v 0]])))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 12 ArithBase__t_add_succ ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** zero_add : forall n : N, add(zero, n) = n *)
Theorem zero_add :
  ArithBase__provable [] [] (tall (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 11 ArithBase__t_zero_add ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** succ_cong (a b : N) : h : a = b |- succ(a) = succ(b) *)
Theorem succ_cong :
  ArithBase__provable [sι (sB "N"); sι (sB "N")] [teq (sB "N") (v 0) (v 1)]
    (teq (sB "N") (sc "succ" [v 0]) (sc "succ" [v 1])).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 10 ArithBase__t_succ_cong ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** succ_add : forall m : N, forall n : N, add(succ(m), n) = succ(add(m, n)) *)
Theorem succ_add :
  ArithBase__provable [] []
    (tall (sB "N")
       (tall (sB "N")
          (teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0]) (sc "succ" [sc "add" [v 1; v 0]])))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 9 ArithBase__t_succ_add ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** succ_is_function : exists f : N -> N, forall n : N, f n = succ(n) *)
Theorem succ_is_function :
  ArithBase__provable [] []
    (tex (sArr (sB "N") (sB "N"))
       (tall (sB "N") (teq (sB "N") (tapp (sB "N") (sB "N") (v 1) (v 0)) (sc "succ" [v 0])))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 8 ArithBase__t_succ_is_function ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** double_succ : forall n : N, double(succ(n)) = succ(add(succ(n), n)) *)
Theorem double_succ :
  ArithBase__provable [] []
    (tall (sB "N")
       (teq (sB "N") (sc "double" [sc "succ" [v 0]]) (sc "succ" [sc "add" [sc "succ" [v 0]; v 0]]))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 7 ArithBase__t_double_succ ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** add_comm : forall m : N, forall n : N, add(m, n) = add(n, m) *)
Theorem add_comm :
  ArithBase__provable [] []
    (tall (sB "N") (tall (sB "N") (teq (sB "N") (sc "add" [v 1; v 0]) (sc "add" [v 0; v 1])))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 4 ArithBase__t_add_comm ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** add_assoc : forall a : N, forall b : N, forall c : N, add(add(a, b), c) = add(a, add(b, c)) *)
Theorem add_assoc :
  ArithBase__provable [] []
    (tall (sB "N")
       (tall (sB "N")
          (tall (sB "N")
             (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0])
                (sc "add" [v 2; sc "add" [v 1; v 0]]))))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 3 ArithBase__t_add_assoc ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** zero_mul : forall n : N, mul(zero, n) = zero *)
Theorem zero_mul :
  ArithBase__provable [] []
    (tall (sB "N") (teq (sB "N") (sc "mul" [sc "zero" []; v 0]) (sc "zero" []))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 2 ArithBase__t_zero_mul ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.

(** zero_add_bis : forall n : N, add(zero, n) = n *)
Theorem zero_add_bis :
  ArithBase__provable [] [] (tall (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO ArithBase__table ArithBase__convs HA__rules ArithBase__derived 0 ArithBase__t_zero_add_bis ArithBase__valid Logic.eq_refl Logic.eq_refl). Qed.


(** Généré par sfc à partir de assoc_facts.formal : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_HA formal_LogicAssoc.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Fichier formal AssocFacts, sur HA *)

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition AssocFacts__table : table :=
  (HA__table ++ [])%list.

Definition AssocFacts__convs : ctable :=
  (HA__convs ++ [])%list.

(** théorème and_reassoc (A B C D : O) : h : ((A /\ B) /\ C) /\ D |- A /\ B /\ C /\ D
    ordre minimal (0,1) ; preuve de 8 nœud(s) *)
Definition AssocFacts__t_and_reassoc : dtemplate :=
  {| dt_name := "and_reassoc";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO; sι sOO];
     dt_hyps := [tand (tand (tand (v 0) (v 1)) (v 2)) (v 3)];
     dt_lprems := [];
     dt_concl := tand (v 0) (tand (v 1) (tand (v 2) (v 3)));
     dt_proof := pr ("cong_and_r", [])
                   [v 0; tand (v 1) (tand (v 2) (v 3)); tand (tand (v 1) (v 2)) (v 3)]
                   [ pr ("and_assoc_l2r", []) [v 1; v 2; v 3] [pax 0];
                     pr ("and_assoc_l2r", []) [v 0; tand (v 1) (v 2); v 3]
                       [ pr ("cong_and_l", [])
                           [tand (v 0) (tand (v 1) (v 2)); tand (tand (v 0) (v 1)) (v 2); v 3]
                           [pr ("and_assoc_l2r", []) [v 0; v 1; v 2] [pax 0]; pax 0] ] ] |}.

(** théorème under_binders (A B C : O) : h : forall n : N, (A \/ B) \/ C -> n = n |- forall n : N, A \/ B \/ C -> n = n
    ordre minimal (1,1) ; preuve de 6 nœud(s) *)
Definition AssocFacts__t_under_binders : dtemplate :=
  {| dt_name := "under_binders";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO; sι sOO; sι sOO];
     dt_hyps := [tall (sB "N") (timp (tor (tor (v 1) (v 2)) (v 3)) (teq (sB "N") (v 0) (v 0)))];
     dt_lprems := [];
     dt_concl := tall (sB "N") (timp (tor (v 1) (tor (v 2) (v 3))) (teq (sB "N") (v 0) (v 0)));
     dt_proof := pr ("cong_all", [sB "N"])
                   [ timp (tor (v 1) (tor (v 2) (v 3))) (teq (sB "N") (v 0) (v 0));
                     timp (tor (tor (v 1) (v 2)) (v 3)) (teq (sB "N") (v 0) (v 0)) ]
                   [ pr ("cong_imp_l", [])
                       [ tor (v 1) (tor (v 2) (v 3));
                         tor (tor (v 1) (v 2)) (v 3);
                         teq (sB "N") (v 0) (v 0) ]
                       [pr ("or_assoc_r2l", []) [v 1; v 2; v 3] [pax 0]; pax 0];
                     pax 0 ] |}.

(** théorème refl_both : forall n : N, n = n /\ add(n, zero) = n
    ordre minimal (1,1) ; preuve de 9 nœud(s) *)
Definition AssocFacts__t_refl_both : dtemplate :=
  {| dt_name := "refl_both";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (tand (teq (sB "N") (v 0) (v 0))
                      (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0)));
     dt_proof := pconv
                   (cc_sym
                      (ccong
                         [ ccong
                             [ cc_refl;
                               ccong
                                 [ cc_trans
                                     (scp "rec" [sB "N"] [v 0; sc "succ" [v 1]; sc "zero" []])
                                     (crule ("add", []) [v 0; sc "zero" []] true)
                                     (crule ("rec_zero", [sB "N"]) [v 0; sc "succ" [v 1]] true);
                                   cc_refl ] ] ]))
                   (tall (sB "N") (tand (teq (sB "N") (v 0) (v 0)) (teq (sB "N") (v 0) (v 0))))
                   (pr ("all_and_r2l", [sB "N"])
                      [teq (sB "N") (v 0) (v 0); teq (sB "N") (v 0) (v 0)]
                      [ pconv
                          (ccong
                             [ cc_refl;
                               ccong
                                 [ ccong
                                     [ cc_trans
                                         (scp "rec" [sB "N"] [v 0; sc "succ" [v 1]; sc "zero" []])
                                         (crule ("add", []) [v 0; sc "zero" []] true)
                                         (crule ("rec_zero", [sB "N"]) [v 0; sc "succ" [v 1]] true);
                                       cc_refl ] ] ])
                          (tand (tall (sB "N") (teq (sB "N") (v 0) (v 0)))
                             (tall (sB "N") (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0))))
                          (pr ("and_I", [])
                             [ tall (sB "N") (teq (sB "N") (v 0) (v 0));
                               tall (sB "N") (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0)) ]
                             [ pr ("all_I", [sB "N"]) [teq (sB "N") (v 0) (v 0)]
                                 [pr ("eq_refl", [sB "N"]) [v 0] []];
                               pr ("all_I", [sB "N"])
                                 [teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0)]
                                 [ pconv
                                     (cc_sym
                                        (ccong
                                           [ cc_trans
                                               (scp "rec" [sB "N"]
                                                  [v 0; sc "succ" [v 1]; sc "zero" []])
                                               (crule ("add", []) [v 0; sc "zero" []] true)
                                               (crule ("rec_zero", [sB "N"]) [v 0; sc "succ" [v 1]]
                                                  true);
                                             cc_refl ]))
                                     (teq (sB "N") (v 0) (v 0))
                                     (pr ("eq_refl", [sB "N"]) [v 0] []) ] ]) ]) |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition AssocFacts__derived : dtable :=
  [ dchecked AssocFacts__t_refl_both;
    dchecked AssocFacts__t_under_binders;
    dchecked AssocFacts__t_and_reassoc;
    dlazy LogicAssoc__t_cong_ex;
    dlazy LogicAssoc__t_cong_all;
    dchecked LogicAssoc__t_cong_imp_r;
    dchecked LogicAssoc__t_cong_imp_l;
    dchecked LogicAssoc__t_cong_or_r;
    dchecked LogicAssoc__t_cong_or_l;
    dchecked LogicAssoc__t_cong_and_r;
    dchecked LogicAssoc__t_cong_and_l;
    dlazy LogicAssoc__t_all_and_r2l;
    dlazy LogicAssoc__t_all_and_l2r;
    dchecked LogicAssoc__t_or_assoc_r2l;
    dchecked LogicAssoc__t_or_assoc_l2r;
    dchecked LogicAssoc__t_and_assoc_r2l;
    dchecked LogicAssoc__t_and_assoc_l2r ].

(** Validité : chaque théorème sans paramètre de sorte est vérifié ici, une fois. *)
Lemma AssocFacts__valid : valid HA__n HA__p HA__hO AssocFacts__table AssocFacts__convs HA__rules AssocFacts__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition AssocFacts__provable := tprovable HA__n HA__p HA__hO AssocFacts__table AssocFacts__convs HA__rules.

(** and_reassoc (A B C D : O) : h : ((A /\ B) /\ C) /\ D |- A /\ B /\ C /\ D *)
Theorem and_reassoc :
  AssocFacts__provable [sι sOO; sι sOO; sι sOO; sι sOO]
    [tand (tand (tand (v 0) (v 1)) (v 2)) (v 3)]
    (tand (v 0) (tand (v 1) (tand (v 2) (v 3)))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO AssocFacts__table AssocFacts__convs HA__rules AssocFacts__derived 2 AssocFacts__t_and_reassoc AssocFacts__valid Logic.eq_refl Logic.eq_refl). Qed.

(** under_binders (A B C : O) : h : forall n : N, (A \/ B) \/ C -> n = n |- forall n : N, A \/ B \/ C -> n = n *)
Theorem under_binders :
  AssocFacts__provable [sι sOO; sι sOO; sι sOO]
    [tall (sB "N") (timp (tor (tor (v 1) (v 2)) (v 3)) (teq (sB "N") (v 0) (v 0)))]
    (tall (sB "N") (timp (tor (v 1) (tor (v 2) (v 3))) (teq (sB "N") (v 0) (v 0)))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO AssocFacts__table AssocFacts__convs HA__rules AssocFacts__derived 1 AssocFacts__t_under_binders AssocFacts__valid Logic.eq_refl Logic.eq_refl). Qed.

(** refl_both : forall n : N, n = n /\ add(n, zero) = n *)
Theorem refl_both :
  AssocFacts__provable [] []
    (tall (sB "N")
       (tand (teq (sB "N") (v 0) (v 0)) (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0)))).
Proof. exact (Kernel.valid_provable HA__n HA__p HA__hO AssocFacts__table AssocFacts__convs HA__rules AssocFacts__derived 0 AssocFacts__t_refl_both AssocFacts__valid Logic.eq_refl Logic.eq_refl). Qed.


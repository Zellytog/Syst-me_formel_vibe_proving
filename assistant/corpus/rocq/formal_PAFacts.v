(** Généré par sfc à partir de pa_facts.formal : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_PA formal_ArithBase.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Fichier formal PAFacts, sur PA *)

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition PAFacts__table : table :=
  (PA__table ++ [ArithBase__s_double])%list.

Definition PAFacts__convs : ctable :=
  (PA__convs ++ [ArithBase__c_double])%list.

(** théorème dn (A : O) : h : ~ ~ A |- A
    ordre minimal (0,1) ; preuve de 7 nœud(s) *)
Definition PAFacts__t_dn : dtemplate :=
  {| dt_name := "dn";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [sι sOO];
     dt_hyps := [timp (timp (v 0) tbot) tbot];
     dt_lprems := [];
     dt_concl := v 0;
     dt_proof := pr ("or_E", []) [v 0; timp (v 0) tbot; v 0]
                   [ pr ("em", []) [v 0] [];
                     pax 0;
                     pr ("bot_E", []) [v 0]
                       [pr ("imp_E", []) [timp (v 0) tbot; tbot] [pax 1; pax 0]] ] |}.

(** théorème stable_zero : forall n : N, ~ ~ n = zero -> n = zero
    ordre minimal (1,1) ; preuve de 4 nœud(s) *)
Definition PAFacts__t_stable_zero : dtemplate :=
  {| dt_name := "stable_zero";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (timp (timp (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot) tbot)
                      (teq (sB "N") (v 0) (sc "zero" [])));
     dt_proof := pr ("all_I", [sB "N"])
                   [ timp (timp (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot) tbot)
                       (teq (sB "N") (v 0) (sc "zero" [])) ]
                   [ pr ("imp_I", [])
                       [ timp (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot) tbot;
                         teq (sB "N") (v 0) (sc "zero" []) ]
                       [pr ("dn", []) [teq (sB "N") (v 0) (sc "zero" [])] [pax 0]] ] |}.

(** théorème zero_dec : forall n : N, n = zero \/ ~ n = zero
    ordre minimal (1,1) ; preuve de 2 nœud(s) *)
Definition PAFacts__t_zero_dec : dtemplate :=
  {| dt_name := "zero_dec";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (tor (teq (sB "N") (v 0) (sc "zero" []))
                      (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot));
     dt_proof := pr ("all_I", [sB "N"])
                   [ tor (teq (sB "N") (v 0) (sc "zero" []))
                       (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot) ]
                   [pr ("em", []) [teq (sB "N") (v 0) (sc "zero" [])] []] |}.

(** théorème nn_zero_add : forall n : N, ~ ~ add(zero, n) = n
    ordre minimal (1,1) ; preuve de 6 nœud(s) *)
Definition PAFacts__t_nn_zero_add : dtemplate :=
  {| dt_name := "nn_zero_add";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (timp (timp (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0)) tbot) tbot);
     dt_proof := pr ("all_I", [sB "N"])
                   [timp (timp (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0)) tbot) tbot]
                   [ pr ("imp_I", [])
                       [timp (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0)) tbot; tbot]
                       [ pr ("imp_E", []) [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); tbot]
                           [ pax 0;
                             pr ("all_E", [sB "N"])
                               [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); v 0]
                               [pr ("zero_add", []) [] []] ] ] ] |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition PAFacts__derived : dtable :=
  [ dchecked PAFacts__t_nn_zero_add;
    dchecked PAFacts__t_zero_dec;
    dchecked PAFacts__t_stable_zero;
    dchecked PAFacts__t_dn;
    dchecked ArithBase__t_zero_add_bis;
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
Lemma PAFacts__valid : valid PA__n PA__p PA__hO PAFacts__table PAFacts__convs PA__rules PAFacts__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition PAFacts__provable := tprovable PA__n PA__p PA__hO PAFacts__table PAFacts__convs PA__rules.

(** dn (A : O) : h : ~ ~ A |- A *)
Theorem dn :
  PAFacts__provable [sι sOO] [timp (timp (v 0) tbot) tbot] (v 0).
Proof. exact (Kernel.valid_provable PA__n PA__p PA__hO PAFacts__table PAFacts__convs PA__rules PAFacts__derived 3 PAFacts__t_dn PAFacts__valid Logic.eq_refl Logic.eq_refl). Qed.

(** stable_zero : forall n : N, ~ ~ n = zero -> n = zero *)
Theorem stable_zero :
  PAFacts__provable [] []
    (tall (sB "N")
       (timp (timp (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot) tbot)
          (teq (sB "N") (v 0) (sc "zero" [])))).
Proof. exact (Kernel.valid_provable PA__n PA__p PA__hO PAFacts__table PAFacts__convs PA__rules PAFacts__derived 2 PAFacts__t_stable_zero PAFacts__valid Logic.eq_refl Logic.eq_refl). Qed.

(** zero_dec : forall n : N, n = zero \/ ~ n = zero *)
Theorem zero_dec :
  PAFacts__provable [] []
    (tall (sB "N")
       (tor (teq (sB "N") (v 0) (sc "zero" [])) (timp (teq (sB "N") (v 0) (sc "zero" [])) tbot))).
Proof. exact (Kernel.valid_provable PA__n PA__p PA__hO PAFacts__table PAFacts__convs PA__rules PAFacts__derived 1 PAFacts__t_zero_dec PAFacts__valid Logic.eq_refl Logic.eq_refl). Qed.

(** nn_zero_add : forall n : N, ~ ~ add(zero, n) = n *)
Theorem nn_zero_add :
  PAFacts__provable [] []
    (tall (sB "N") (timp (timp (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0)) tbot) tbot)).
Proof. exact (Kernel.valid_provable PA__n PA__p PA__hO PAFacts__table PAFacts__convs PA__rules PAFacts__derived 0 PAFacts__t_nn_zero_add PAFacts__valid Logic.eq_refl Logic.eq_refl). Qed.


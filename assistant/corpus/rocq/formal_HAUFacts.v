(** Généré par sfc à partir de hau_facts.formal : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_HAU translate_HAtoHAU theory_HA formal_ArithBase.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Fichier formal HAUFacts, sur HAU *)

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition HAUFacts__table : table :=
  (HAU__table ++ [HA__s_le; ArithBase__s_double])%list.

Definition HAUFacts__convs : ctable :=
  (HAU__convs ++ [HA__c_le; ArithBase__c_double])%list.

(** théorème add_zero_zero : add(zero, zero) = zero
    ordre minimal (1,1) ; preuve de 2 nœud(s) *)
Definition HAUFacts__t_add_zero_zero : dtemplate :=
  {| dt_name := "add_zero_zero";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := teq (sB "N") (sc "add" [sc "zero" []; sc "zero" []]) (sc "zero" []);
     dt_proof := pr ("all_E", [sB "N"])
                   [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); sc "zero" []]
                   [pr ("zero_add", []) [] []] |}.

(** théorème le_zero : forall n : N, le(zero, n)
    ordre minimal (1,1) ; preuve de 5 nœud(s) *)
Definition HAUFacts__t_le_zero : dtemplate :=
  {| dt_name := "le_zero";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N") (sc "le" [sc "zero" []; v 0]);
     dt_proof := pr ("all_I", [sB "N"]) [sc "le" [sc "zero" []; v 0]]
                   [ pconv
                       (cc_trans
                          (tex (sB "N")
                             (teq (sB "N") (scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 0])
                                (v 1)))
                          (ccong [ccong [crule ("add", []) [sc "zero" []; v 0] true; cc_refl]])
                          (cc_sym
                             (cc_trans
                                (tex (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 1)))
                                (crule ("le", []) [sc "zero" []; v 0] true)
                                (ccong [ccong [crule ("add", []) [sc "zero" []; v 0] true; cc_refl]]))))
                       (tex (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 1)))
                       (pr ("ex_I", [sB "N"])
                          [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 1); v 0]
                          [ pr ("all_E", [sB "N"])
                              [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); v 0]
                              [pr ("zero_add", []) [] []] ]) ] |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition HAUFacts__derived : dtable :=
  [ dchecked HAUFacts__t_le_zero;
    dchecked HAUFacts__t_add_zero_zero;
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
    dchecked ArithBase__t_add_zero;
    dchecked HAtoHAU__t_induction ].

(** Validité : chaque théorème sans paramètre de sorte est vérifié ici, une fois. *)
Lemma HAUFacts__valid : valid HAU__n HAU__p HAU__hO HAUFacts__table HAUFacts__convs HAU__rules HAUFacts__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition HAUFacts__provable := tprovable HAU__n HAU__p HAU__hO HAUFacts__table HAUFacts__convs HAU__rules.

(** add_zero_zero : add(zero, zero) = zero *)
Theorem add_zero_zero :
  HAUFacts__provable [] [] (teq (sB "N") (sc "add" [sc "zero" []; sc "zero" []]) (sc "zero" [])).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAUFacts__table HAUFacts__convs HAU__rules HAUFacts__derived 1 HAUFacts__t_add_zero_zero HAUFacts__valid Logic.eq_refl Logic.eq_refl). Qed.

(** le_zero : forall n : N, le(zero, n) *)
Theorem le_zero :
  HAUFacts__provable [] [] (tall (sB "N") (sc "le" [sc "zero" []; v 0])).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAUFacts__table HAUFacts__convs HAU__rules HAUFacts__derived 0 HAUFacts__t_le_zero HAUFacts__valid Logic.eq_refl Logic.eq_refl). Qed.


(** Généré par sfc à partir de pred_facts.formal : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_HAPred formal_ArithBase.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Fichier formal PredFacts, sur HAPred *)

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition PredFacts__table : table :=
  (HAPred__table ++ [ArithBase__s_double])%list.

Definition PredFacts__convs : ctable :=
  (HAPred__convs ++ [ArithBase__c_double])%list.

(** théorème pred_add_succ : forall n : N, pred(add(zero, succ(n))) = n
    ordre minimal (1,1) ; preuve de 4 nœud(s) *)
Definition PredFacts__t_pred_add_succ : dtemplate :=
  {| dt_name := "pred_add_succ";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [];
     dt_hyps := [];
     dt_lprems := [];
     dt_concl := tall (sB "N")
                   (teq (sB "N") (sc "pred" [sc "add" [sc "zero" []; sc "succ" [v 0]]]) (v 0));
     dt_proof := pr ("all_I", [sB "N"])
                   [teq (sB "N") (sc "pred" [sc "add" [sc "zero" []; sc "succ" [v 0]]]) (v 0)]
                   [ pconv
                       (cc_trans
                          (teq (sB "N") (scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 0])
                             (v 0))
                          (ccong [crule ("add", []) [sc "zero" []; v 0] true; cc_refl])
                          (cc_sym
                             (ccong
                                [ cc_trans
                                    (sc "pred"
                                       [ sc "succ"
                                           [scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 0]] ])
                                    (ccong
                                       [ cc_trans
                                           (scp "rec" [sB "N"]
                                              [sc "zero" []; sc "succ" [v 1]; sc "succ" [v 0]])
                                           (crule ("add", []) [sc "zero" []; sc "succ" [v 0]] true)
                                           (crule ("rec_succ", [sB "N"])
                                              [sc "zero" []; sc "succ" [v 1]; v 0]
                                              true) ])
                                    (crule ("pred_succ", [])
                                       [scp "rec" [sB "N"] [sc "zero" []; sc "succ" [v 1]; v 0]]
                                       true);
                                  cc_refl ])))
                       (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0))
                       (pr ("all_E", [sB "N"])
                          [teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0); v 0]
                          [pr ("zero_add", []) [] []]) ] |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition PredFacts__derived : dtable :=
  [ dchecked PredFacts__t_pred_add_succ;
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
Lemma PredFacts__valid : valid HAPred__n HAPred__p HAPred__hO PredFacts__table PredFacts__convs HAPred__rules PredFacts__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition PredFacts__provable := tprovable HAPred__n HAPred__p HAPred__hO PredFacts__table PredFacts__convs HAPred__rules.

(** pred_add_succ : forall n : N, pred(add(zero, succ(n))) = n *)
Theorem pred_add_succ :
  PredFacts__provable [] []
    (tall (sB "N") (teq (sB "N") (sc "pred" [sc "add" [sc "zero" []; sc "succ" [v 0]]]) (v 0))).
Proof. exact (Kernel.valid_provable HAPred__n HAPred__p HAPred__hO PredFacts__table PredFacts__convs HAPred__rules PredFacts__derived 0 PredFacts__t_pred_add_succ PredFacts__valid Logic.eq_refl Logic.eq_refl). Qed.


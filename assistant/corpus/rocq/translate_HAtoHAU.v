(** Généré par sfc à partir de ha_to_hau.translate : ne pas modifier. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel Gen.
From SFGen Require Import theory_HAU theory_HA formal_ArithBase.

Local Open Scope string_scope.
Local Notation v i := (rvar i rnil).

(** * Traduction identité HAtoHAU : de HA vers HAU *)

(** Obligations (règles de HA prouvées dans HAU) : induction.
    Formal transportés, revérifiés dans HAU : ArithBase. *)

(** Les tables : celles de la théorie, étendues par les définitions. *)
Definition HAtoHAU__table : table :=
  (HAU__table ++ [HA__s_le; ArithBase__s_double])%list.

Definition HAtoHAU__convs : ctable :=
  (HAU__convs ++ [HA__c_le; ArithBase__c_double])%list.

(** règle dérivée (prémisses locales) induction (P : [N] -> O) (t : N) : base ; step ==> P(t)
    ordre minimal (1,1) ; preuve de 5 nœud(s) *)
Definition HAtoHAU__t_induction : dtemplate :=
  {| dt_name := "induction";
     dt_arity := 0;
     dt_guards := [];
     dt_ctx := [SSpec [sι (sB "N")] sOO; sι (sB "N")];
     dt_hyps := [];
     dt_lprems := [ pair "base" {| tp_ext := []; tp_hyps := []; tp_goal := var 0 [sc "zero" []] |};
                    pair "step"
                      {| tp_ext := [sι (sB "N")];
                         tp_hyps := [var 1 [v 0]];
                         tp_goal := var 1 [sc "succ" [v 0]] |} ];
     dt_concl := var 0 [v 1];
     dt_proof := pr ("all_E", [sB "N"]) [var 1 [v 0]; v 1]
                   [ pr ("ind_univ", []) [var 1 [v 0]]
                       [pr ("base", []) [] []; pr ("step", []) [v 0] [pax 0]] ] |}.

(** Les règles dérivées, la plus récente en tête. *)
Definition HAtoHAU__derived : dtable :=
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
    dchecked ArithBase__t_add_zero;
    dchecked HAtoHAU__t_induction ].

(** Validité : chaque théorème sans paramètre de sorte est vérifié ici, une fois. *)
Lemma HAtoHAU__valid : valid HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived.
Proof. apply valid_b_valid. vm_compute. reflexivity. Qed.

Definition HAtoHAU__provable := tprovable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules.

(** transporté de ArithBase : add_zero : forall n : N, add(n, zero) = n *)
Theorem add_zero_HAtoHAU :
  HAtoHAU__provable [] [] (tall (sB "N") (teq (sB "N") (sc "add" [v 0; sc "zero" []]) (v 0))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 13 ArithBase__t_add_zero HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : add_succ : forall m : N, forall n : N, add(m, succ(n)) = succ(add(m, n)) *)
Theorem add_succ_HAtoHAU :
  HAtoHAU__provable [] []
    (tall (sB "N")
       (tall (sB "N")
          (teq (sB "N") (sc "add" [v 1; sc "succ" [v 0]]) (sc "succ" [sc "add" [v 1; v 0]])))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 12 ArithBase__t_add_succ HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : zero_add : forall n : N, add(zero, n) = n *)
Theorem zero_add_HAtoHAU :
  HAtoHAU__provable [] [] (tall (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 11 ArithBase__t_zero_add HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : succ_cong (a b : N) : h : a = b |- succ(a) = succ(b) *)
Theorem succ_cong_HAtoHAU :
  HAtoHAU__provable [sι (sB "N"); sι (sB "N")] [teq (sB "N") (v 0) (v 1)]
    (teq (sB "N") (sc "succ" [v 0]) (sc "succ" [v 1])).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 10 ArithBase__t_succ_cong HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : succ_add : forall m : N, forall n : N, add(succ(m), n) = succ(add(m, n)) *)
Theorem succ_add_HAtoHAU :
  HAtoHAU__provable [] []
    (tall (sB "N")
       (tall (sB "N")
          (teq (sB "N") (sc "add" [sc "succ" [v 1]; v 0]) (sc "succ" [sc "add" [v 1; v 0]])))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 9 ArithBase__t_succ_add HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : succ_is_function : exists f : N -> N, forall n : N, f n = succ(n) *)
Theorem succ_is_function_HAtoHAU :
  HAtoHAU__provable [] []
    (tex (sArr (sB "N") (sB "N"))
       (tall (sB "N") (teq (sB "N") (tapp (sB "N") (sB "N") (v 1) (v 0)) (sc "succ" [v 0])))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 8 ArithBase__t_succ_is_function HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : double_succ : forall n : N, double(succ(n)) = succ(add(succ(n), n)) *)
Theorem double_succ_HAtoHAU :
  HAtoHAU__provable [] []
    (tall (sB "N")
       (teq (sB "N") (sc "double" [sc "succ" [v 0]]) (sc "succ" [sc "add" [sc "succ" [v 0]; v 0]]))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 7 ArithBase__t_double_succ HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : add_comm : forall m : N, forall n : N, add(m, n) = add(n, m) *)
Theorem add_comm_HAtoHAU :
  HAtoHAU__provable [] []
    (tall (sB "N") (tall (sB "N") (teq (sB "N") (sc "add" [v 1; v 0]) (sc "add" [v 0; v 1])))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 4 ArithBase__t_add_comm HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : add_assoc : forall a : N, forall b : N, forall c : N, add(add(a, b), c) = add(a, add(b, c)) *)
Theorem add_assoc_HAtoHAU :
  HAtoHAU__provable [] []
    (tall (sB "N")
       (tall (sB "N")
          (tall (sB "N")
             (teq (sB "N") (sc "add" [sc "add" [v 2; v 1]; v 0])
                (sc "add" [v 2; sc "add" [v 1; v 0]]))))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 3 ArithBase__t_add_assoc HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : zero_mul : forall n : N, mul(zero, n) = zero *)
Theorem zero_mul_HAtoHAU :
  HAtoHAU__provable [] []
    (tall (sB "N") (teq (sB "N") (sc "mul" [sc "zero" []; v 0]) (sc "zero" []))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 2 ArithBase__t_zero_mul HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.

(** transporté de ArithBase : zero_add_bis : forall n : N, add(zero, n) = n *)
Theorem zero_add_bis_HAtoHAU :
  HAtoHAU__provable [] [] (tall (sB "N") (teq (sB "N") (sc "add" [sc "zero" []; v 0]) (v 0))).
Proof. exact (Kernel.valid_provable HAU__n HAU__p HAU__hO HAtoHAU__table HAtoHAU__convs HAU__rules HAtoHAU__derived 0 ArithBase__t_zero_add_bis HAtoHAU__valid Logic.eq_refl Logic.eq_refl). Qed.


(** * Le système libre dans les pré-assemblées

    Pour tout cadre d'évidence F, [PA F] ([Models/PreAsm.v]) est une CCC à
    homsets propositionnels munie d'un tripos : [TriposFree.tripos_free_lmodel]
    s'applique et donne le **modèle intensionnel** du système libre d'ordre
    (n,p) ([pa_free_lmodel]). Avec [exp_retract], le type A → B est
    interprété par l'exponentielle de [PA F] — toutes les fonctions, avec
    E(f) = ⋀_x (E x ⇒ E(f x)) — et Ω par (Φ, ⊤) avec l'égalité de Leibniz :
    ni l'extensionnalité des fonctions ni celle des propositions ne sont
    imposées par le modèle.

    Comme pour Q[E] : un cadre cohérent donne un système libre cohérent
    ([pa_free_consistent]). *)

From Category Require Import Lib Theory.Category Structure.Terminal Structure.Cartesian
  Structure.Cartesian.Closed.
From Stdlib Require Import List.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Vectors.
From SF.Logic Require Import Judgment Propositional.
From SF.Functional Require Import Arrow Graded.
From SF.Quantifiers Require Import Quant Order.
From SF.Models Require Import PSet Frame Semantics Hyperdoctrine Logic Tripos CCCGen TriposModel PreAsm.
From SF.Free Require Import Free CCCFree TriposFree.

Set Default Proof Using "All".

Section PAFree.

Context (F : frame).
Context (S : Type) (n p : bound) (hO : inb S n p tO = true) (K : spec (srt S n p) -> Type).
Context (B : S -> pa F) (Rt : arr_retract (PA F)).

Local Notation So := (So (pa_tripos F) S n p B Rt).

Context (Ik : forall σ, K σ -> Semantics.ictx (PA F) So (dom σ) ~> So (cod σ)).

(** Le modèle du système libre dans [PA F]. *)
Definition pa_free_lmodel : lmodel (Free S n p hO K) (PA F) :=
  tripos_free_lmodel (pa_tripos F) S n p hO K B Rt (pa_prop_homs F) Ik.

(** **Cohérence** : dans un cadre cohérent, le système libre ne prouve
    pas ⊥. *)
Theorem pa_free_consistent :
  (forall e, ~ fent (F := F) ftop e fbot) ->
  ~ provable (Free S n p hO K) [] [] (Bot (H := free_hasbot S n p hO K) (Γ := [])).
Proof.
  intros Hc Hd.
  destruct (tripos_free_sound_closed (pa_tripos F) S n p hO K B Rt (pa_prop_homs F) Ik _ Hd) as [e He].
  apply (Hc (e_comp (e_pair e_id e_top) e)).
  specialize (He tt).
  change (fent (fand ftop ftop) e fbot) in He.
  eapply Frame.f_comp; [apply Frame.f_pair; [apply Frame.f_id|apply Frame.f_top]|exact He].
Qed.

End PAFree.

(** Le cas (ω,ω), avec les flèches interprétées par les exponentielles. *)
Definition pa_free_omega_lmodel (F : frame) (S : Type) (K : spec (osrt S) -> Type) (B : S -> pa F)
  (Ik : forall σ, K σ -> Semantics.ictx (PA F) (So (pa_tripos F) S omega omega B exp_retract) (dom σ)
                         ~> So (pa_tripos F) S omega omega B exp_retract (cod σ)) :
  lmodel (Free_omega S K) (PA F) :=
  pa_free_lmodel F S omega omega eq_refl K B exp_retract Ik.

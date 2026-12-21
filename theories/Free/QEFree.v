(** * Le système libre dans Q[E]

    Pour tout cadre d'évidence F, [QE F] est une CCC à homsets
    propositionnels munie d'un tripos ([Models/QE.v]) : le théorème
    [TriposFree.tripos_free_lmodel] s'applique. Toute signature (S, K)
    dont les sortes de base sont interprétées par des objets de Q[E] et les
    constantes par des morphismes donne un modèle du système libre d'ordre
    (n,p) ([qe_free_lmodel]), avec les flèches interprétées par un rétract
    d'exponentielle quelconque (par défaut l'exponentielle elle-même).

    Conséquence : si le cadre est **cohérent** (aucune évidence de ⊤ vers ⊥),
    le système libre ne prouve pas ⊥ ([qe_free_consistent]). *)

From Category Require Import Lib Theory.Category Structure.Terminal Structure.Cartesian
  Structure.Cartesian.Closed.
From Stdlib Require Import List.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Vectors.
From SF.Logic Require Import Judgment Propositional.
From SF.Functional Require Import Arrow Graded.
From SF.Quantifiers Require Import Quant Order.
From SF.Models Require Import PSet Frame Semantics Hyperdoctrine Logic Tripos CCCGen TriposModel QE.
From SF.Free Require Import Free CCCFree TriposFree.

Set Default Proof Using "All".

Section QEFree.

Context (F : frame).
Context (S : Type) (n p : bound) (hO : inb S n p tO = true) (K : spec (srt S n p) -> Type).
Context (B : S -> qobj F) (Rt : arr_retract (QE F)).

Local Notation So := (So (qe_tripos F) S n p B Rt).

Context (Ik : forall σ, K σ -> Semantics.ictx (QE F) So (dom σ) ~> So (cod σ)).

(** Le modèle du système libre dans Q[E]. *)
Definition qe_free_lmodel : lmodel (Free S n p hO K) (QE F) :=
  tripos_free_lmodel (qe_tripos F) S n p hO K B Rt (qe_prop_homs F) Ik.

(** **Cohérence** : dans un cadre cohérent, le système libre ne prouve
    pas ⊥. *)
Theorem qe_free_consistent :
  (forall e, ~ fent (F := F) ftop e fbot) ->
  ~ provable (Free S n p hO K) [] [] (Bot (H := free_hasbot S n p hO K) (Γ := [])).
Proof.
  intros Hc Hd.
  destruct (tripos_free_sound_closed (qe_tripos F) S n p hO K B Rt (qe_prop_homs F) Ik _ Hd) as [e He].
  apply (Hc (e_comp (e_pair e_id e_top) e)).
  specialize (He tt).
  change (fent (fand ftop ftop) e fbot) in He.
  eapply Frame.f_comp; [apply Frame.f_pair; [apply Frame.f_id|apply Frame.f_top]|exact He].
Qed.

End QEFree.

(** Le cas (ω,ω), avec les flèches interprétées par les exponentielles. *)
Definition qe_free_omega_lmodel (F : frame) (S : Type) (K : spec (osrt S) -> Type) (B : S -> qobj F)
  (Ik : forall σ, K σ -> Semantics.ictx (QE F) (So (qe_tripos F) S omega omega B exp_retract) (dom σ)
                         ~> So (qe_tripos F) S omega omega B exp_retract (cod σ)) :
  lmodel (Free_omega S K) (QE F) :=
  qe_free_lmodel F S omega omega eq_refl K B exp_retract Ik.

(** ** La cohérence du système libre

    Dans le cadre [prop_frame] (Φ = Prop), avec les sortes de base
    interprétées par l'objet terminal et chaque constante par un morphisme
    « par défaut », on obtient : **le système libre, sur n'importe quelle
    signature et à n'importe quel ordre (n,p), ne prouve pas ⊥**. *)

Section Consistency.

Context (S : Type) (n p : bound) (hO : inb S n p tO = true) (K : spec (srt S n p) -> Type).

Local Notation PF := prop_frame.
Local Notation B0 := (fun _ : S => qunit PF).
Local Notation fsem0 := (fsem (qe_tripos PF) S B0 exp_retract).

(** Un élément par défaut de chaque sorte, au-dessus de n'importe quel objet. *)
Definition qconst_top (X : qobj PF) : qmor PF X (qOm PF).
Proof.
  refine (Build_qmor PF X (qOm PF) (fun _ => @ftop PF) _). exists tt. intros x x'. cbn. tauto.
Defined.

Fixpoint qdefault (t : fty S) : forall X : qobj PF, qmor PF X (fsem0 t) :=
  match t as t0 return forall X : qobj PF, qmor PF X (fsem0 t0) with
  | tbase b => fun X => @one (QE PF) _ X
  | tO => fun X => qconst_top X
  | tarr a b => fun X => qcurry PF (qdefault b (qprod PF X (qprod PF (qunit PF) (qexp PF (qunit PF) (fsem0 a)))))
  end.

Definition qdefault_Ik : forall σ, K σ -> Semantics.ictx (QE PF) (So (qe_tripos PF) S n p B0 exp_retract) (dom σ)
                                       ~> So (qe_tripos PF) S n p B0 exp_retract (cod σ) :=
  fun σ _ => qdefault (proj1_sig (cod σ)) _.

Theorem free_consistent : ~ provable (Free S n p hO K) [] [] (Bot (H := free_hasbot S n p hO K) (Γ := [])).
Proof.
  apply (qe_free_consistent PF S n p hO K B0 exp_retract qdefault_Ik).
  intros e H. cbn in H. apply (H Logic.I False). exists False. cbn. tauto.
Qed.

End Consistency.

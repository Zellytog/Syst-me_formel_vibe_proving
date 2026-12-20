(** * Systèmes engendrés dans une CCC quelconque

    Pour un système de calcul engendré par des règles ([generated]), il
    suffit que les données (un objet par sorte, un morphisme par symbole)
    valident chaque règle, dans son propre contexte, pour qu'elles valident
    toute la conversion ([ccc_generated]), pourvu que les homsets de la CCC
    soient propositionnels ([prop_homs]) : la clôture par substitution est
    interprétée par la composition, la clôture sous les lieurs par la
    curryfication. C'est la version catégorique de
    [Tarski.pset_generated]. On obtient alors un modèle du calcul par
    Lawvere–Lambek–Scott ([gen_model]).

    On donne aussi quelques calculs utiles dans [stm] : une abstraction sans
    variable liée ([lam0]) et l'objet ⟦[ι b]⟧ = 1 × ⟦b⟧^1 ([d1]). *)

From Category Require Import Lib Theory.Category Theory.Functor
  Structure.Terminal Structure.Cartesian Structure.Cartesian.Closed.
From Stdlib Require Import List.
Import ListNotations.
From SF.Syntax Require Import Spec Terms Vectors Syn.
From SF.Calculus Require Import System Rules SynConv.
From SF.Models Require Import Semantics LLS Calculus Tripos.

Local Notation ι a := (Spec [] a).

Set Default Proof Using "All".

Section D1.
Context {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.

(** L'évaluation en l'unique point de 1 : A^1 → A. *)
Definition d1 {A : obj[C]} : A ^ 1 ~> A := eval ∘ (id △ one).

Lemma d1_curry {X A : obj[C]} (g : X × 1 ~> A) : d1 ∘ curry g ≈ g ∘ (id △ one).
Proof.
  unfold d1. rewrite <- comp_assoc.
  transitivity (eval ∘ first (curry g) ∘ (id △ one)).
  - rewrite <- comp_assoc. apply compose_respects; [reflexivity|].
    unfold first. apply prod_ext; cnorm; [reflexivity|apply one_unique].
  - rewrite eval_first, uncurry_curry. reflexivity.
Qed.

End D1.

Section Gen.
Context {Srt : Type} {Sym : spec Srt -> Type}.
Context (C : Category) {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.
Context (So : Srt -> obj[C]).
Context (Iy : forall σ, Sym σ -> ictx C So (dom σ) ~> So (cod σ)).

Local Notation tm := (Terms.tm Sym).
Local Notation stm := (stm C So Iy).
Local Notation sargs := (sargs C So Iy).
Local Notation stms := (stms C So Iy).
Local Notation penv := (penv C So).
Local Notation ext := (ext C So).
Local Notation env := (env C So).

(** Sous un lieur vide, rien ne change. *)
Lemma stm_ext0 {Γ s} (t : tm Γ s) {X} (ρ : env Γ X) : stm t (ext [] ρ) ≈ stm t ρ ∘ exl.
Proof.
  rewrite stm_nat. apply stm_ext. intros σ x. unfold env_comp.
  change (ext [] ρ σ x) with (ext [] ρ σ (vr [] x)). rewrite ext_vr. reflexivity.
Qed.

(** Un terme t de sorte b, vu dans ⟦[ι b]⟧ puis ramené à ⟦b⟧. *)
Lemma d1_lam0 {Γ b} (t : tm Γ b) {X} (ρ : env Γ X) :
  d1 ∘ lam C So (σ := ι b) (stm t (ext [] ρ)) ≈ stm t ρ.
Proof.
  change (lam C So (σ := ι b) (stm t (ext [] ρ))) with (curry (stm t (ext [] ρ))).
  rewrite d1_curry, stm_ext0, <- comp_assoc, exl_fork. apply id_right.
Qed.

Lemma stms_ext_penv D {Γ b} (u : tm (D ++ Γ) b) :
  stm u (ext D (penv Γ)) ≈ stm u (penv (D ++ Γ)) ∘ sp_from C So D Γ.
Proof. rewrite stm_nat. apply stm_ext. apply ext_penv. Qed.

Context {I : Type} (rules : I -> rule Sym).
Context (Hr : forall i, stm (r_lhs (rules i)) (penv (r_ctx (rules i))) ≈ stm (r_rhs (rules i)) (penv (r_ctx (rules i)))).

Lemma ccc_generated_mut :
  (forall Γ s (t u : tm Γ s), gconv rules Γ s t u -> inhabited (stm t (penv Γ) ≈ stm u (penv Γ))) /\
  (forall Γ Θ (a a' : args Sym Γ Θ), gargs rules Γ Θ a a' -> inhabited (sargs a (penv Γ) ≈ sargs a' (penv Γ))).
Proof.
  apply gconv_gargs_ind.
  - intros i. constructor. apply Hr.
  - intros; constructor; reflexivity.
  - intros Γ s t u _ [IH]. constructor. symmetry; exact IH.
  - intros Γ s t u w _ [IH1] _ [IH2]. constructor. etransitivity; [exact IH1|exact IH2].
  - intros Γ Δ s t t' v v' _ [IHt] _ [IHv]. constructor.
    rewrite (stm_vsubst C So Iy t v (penv Δ)), (stm_vsubst C So Iy t' v' (penv Δ)).
    rewrite IHt, IHv. reflexivity.
  - intros; constructor; reflexivity.
  - intros Γ σ Θ u u' a a' _ [IHu] _ [IHa]. constructor. cbn [Semantics.sargs].
    apply fork_respects; [exact IHa|]. apply lam_respects.
    rewrite !stms_ext_penv. rewrite IHu. reflexivity.
Qed.

(** Les égalités de morphismes de category-theory sont à valeurs dans
    [Type] ; la conversion engendrée est une relation inductive dans [Prop].
    Pour passer de l'une à l'autre, on demande que les homsets soient
    **propositionnels** : c'est le cas dès que ≈ est (définitionnellement)
    une proposition, par exemple pour les setoïdes ou les assemblées. *)
Definition prop_homs : Type := forall (x y : obj[C]) (f g : x ~> y), inhabited (f ≈ g) -> f ≈ g.

Context (Hprop : prop_homs).

Theorem ccc_generated Γ s (t u : tm Γ s) :
  conv (generated rules) t u -> stm t (penv Γ) ≈ stm u (penv Γ).
Proof. intros Hcv. apply Hprop. exact (proj1 ccc_generated_mut _ _ _ _ Hcv). Qed.

(** Le modèle du calcul engendré. *)
Definition gen_model : cmodel (generated rules) C := lls_model (generated rules) C So Iy ccc_generated.

End Gen.

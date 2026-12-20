(** * Triposes au-dessus d'une catégorie cartésienne fermée

    Un **tripos** au-dessus d'une CCC C (à la Hyland–Johnstone–Pitts, mais
    sur une base quelconque plutôt que Set) est une hyperdoctrine de Heyting
    H au-dessus de C ([Hyperdoctrine.v]) munie de :
    - quantificateurs ∀ ⊣ et ⊣ ∃ le long de **toutes** les projections
      exl : X × Y → X, qui vérifient la condition de **Beck–Chevalley**
      le long de **tous** les morphismes f : X' → X de C ;
    - pour chaque objet A, une **égalité** à la Lawvere : le plus petit
      prédicat sur A × A vrai le long de la diagonale ;
    - un **prédicat générique** : un objet Ω et σ ∈ H(Ω) tels que tout
      prédicat p ∈ H(X) est équivalent à χ_p*(σ) pour un χ_p : X → Ω
      (non nécessairement unique).

    Beck–Chevalley n'est demandé que dans le sens non trivial ; l'autre
    sens découle des adjonctions ([all_bc_r], [ex_bc_l]). De même, l'égalité
    est demandée sans paramètres ; sa forme paramétrée
    E(x₁, x₀) au-dessus de (Γ × A) × A, plus petit prédicat vrai le long de
    Γ × A → (Γ × A) × A, s'en déduit avec ∀ et Beck–Chevalley
    ([eq_least_param]). *)

From Category Require Import Lib Theory.Category Structure.Terminal Structure.Cartesian
  Structure.Cartesian.Closed.
From SF.Models Require Import Hyperdoctrine.

Set Default Proof Using "All".

Record tripos (C : Category) {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC} := {
  tp_hd :> hyperdoctrine C;
  tp_all : forall X Y, pred tp_hd (X × Y) -> pred tp_hd X;
  tp_ex : forall X Y, pred tp_hd (X × Y) -> pred tp_hd X;
  tp_all_adj : forall X Y (q : pred tp_hd X) (p : pred tp_hd (X × Y)),
      ple (reidx exl q) p <-> ple q (tp_all X Y p);
  tp_ex_adj : forall X Y (p : pred tp_hd (X × Y)) (q : pred tp_hd X),
      ple (tp_ex X Y p) q <-> ple p (reidx exl q);
  tp_all_bc : forall X X' Y (f : X' ~> X) (p : pred tp_hd (X × Y)),
      ple (tp_all X' Y (reidx (first f) p)) (reidx f (tp_all X Y p));
  tp_ex_bc : forall X X' Y (f : X' ~> X) (p : pred tp_hd (X × Y)),
      ple (reidx f (tp_ex X Y p)) (tp_ex X' Y (reidx (first f) p));
  tp_eq : forall A, pred tp_hd (A × A);
  tp_eq_refl : forall A, ple ptop (reidx (id △ id) (tp_eq A));
  tp_eq_least : forall A (q : pred tp_hd (A × A)), ple ptop (reidx (id △ id) q) -> ple (tp_eq A) q;
  tp_Om : obj[C];
  tp_sig : pred tp_hd tp_Om;
  tp_chi : forall X, pred tp_hd X -> X ~> tp_Om;
  tp_chi_l : forall X (p : pred tp_hd X), ple (reidx (tp_chi X p) tp_sig) p;
  tp_chi_r : forall X (p : pred tp_hd X), ple p (reidx (tp_chi X p) tp_sig)
}.

Arguments tp_hd {C CT CC CL} t.
Arguments tp_all {C CT CC CL} t X Y p.
Arguments tp_ex {C CT CC CL} t X Y p.
Arguments tp_eq {C CT CC CL} t A.
Arguments tp_Om {C CT CC CL} t.
Arguments tp_sig {C CT CC CL} t.
Arguments tp_chi {C CT CC CL} t {X} p.

(** ** Égalité de morphismes vers un produit *)

Lemma prod_ext {C : Category} {CC : @Cartesian C} {X Y Z : obj[C]} (f g : X ~> Y × Z) :
  exl ∘ f ≈ exl ∘ g -> exr ∘ f ≈ exr ∘ g -> f ≈ g.
Proof.
  intros H1 H2. transitivity ((exl ∘ g) △ (exr ∘ g)).
  - apply (snd (ump_products _ _ _)); split; assumption.
  - symmetry; apply (snd (ump_products _ _ _)); split; reflexivity.
Qed.

(** Normalisation : composition associée à droite, composé d'un couple, projections d'un couple,
    identités. *)
Ltac cnorm :=
  repeat progress (rewrite <- ?comp_assoc; rewrite <- ?fork_comp; rewrite ?exl_fork, ?exr_fork, ?id_left, ?id_right).

(** ** Calcul à équivalence près dans une hyperdoctrine *)

Section Equiv.
Context {C : Category} {H : hyperdoctrine C}.

Local Notation "p ≤ q" := (ple (h := H) p q) (at level 70).

(** Équivalence de deux prédicats. *)
Definition peq {X} (p q : pred H X) : Prop := p ≤ q /\ q ≤ p.

Local Notation "p ≡ q" := (peq p q) (at level 70).

Lemma peq_refl {X} (p : pred H X) : p ≡ p.
Proof. split; apply ple_refl. Qed.

Lemma peq_sym {X} (p q : pred H X) : p ≡ q -> q ≡ p.
Proof. intros [H1 H2]; split; assumption. Qed.

Lemma peq_trans {X} (p q r : pred H X) : p ≡ q -> q ≡ r -> p ≡ r.
Proof. intros [H1 H2] [H3 H4]; split; eapply ple_trans; eassumption. Qed.

Lemma reidx_peq {X Y} (f : X ~> Y) (p q : pred H Y) : p ≡ q -> reidx f p ≡ reidx f q.
Proof. intros [H1 H2]; split; apply reidx_mono; assumption. Qed.

Lemma reidx_eqv {X Y} (f g : X ~> Y) (p : pred H Y) : f ≈ g -> reidx f p ≡ reidx g p.
Proof. intros E; split; apply reidx_proper; [exact E|symmetry; exact E]. Qed.

Lemma reidx_comp_peq {X Y Z} (f : Y ~> Z) (g : X ~> Y) (p : pred H Z) :
  reidx (f ∘ g) p ≡ reidx g (reidx f p).
Proof. apply reidx_comp. Qed.

Lemma reidx_id_peq {X} (p : pred H X) : reidx id p ≡ p.
Proof. apply reidx_id. Qed.

(** Réindexer le long d'un composé, à égalité de morphismes près. *)
Lemma reidx_along {X Y Z} (h : X ~> Z) (f : Y ~> Z) (g : X ~> Y) (p : pred H Z) :
  h ≈ f ∘ g -> reidx h p ≡ reidx g (reidx f p).
Proof. intros E. eapply peq_trans; [apply reidx_eqv, E|apply reidx_comp_peq]. Qed.

Lemma imp_peq {X} (p p' q q' : pred H X) : p ≡ p' -> q ≡ q' -> pimp p q ≡ pimp p' q'.
Proof.
  intros [P1 P2] [Q1 Q2]. split; apply imp_adj.
  - eapply ple_trans; [|exact Q1]. eapply ple_trans; [|apply imp_eval].
    apply and_intro; [apply and_l|]. eapply ple_trans; [apply and_r|exact P2].
  - eapply ple_trans; [|exact Q2]. eapply ple_trans; [|apply imp_eval].
    apply and_intro; [apply and_l|]. eapply ple_trans; [apply and_r|exact P1].
Qed.

Lemma and_peq {X} (p p' q q' : pred H X) : p ≡ p' -> q ≡ q' -> pand p q ≡ pand p' q'.
Proof. intros [P1 P2] [Q1 Q2]. split; apply and_mono; assumption. Qed.

Lemma or_peq {X} (p p' q q' : pred H X) : p ≡ p' -> q ≡ q' -> por p q ≡ por p' q'.
Proof.
  intros [P1 P2] [Q1 Q2]. split; apply or_elim.
  all: first [eapply ple_trans; [eassumption|apply or_l] | eapply ple_trans; [eassumption|apply or_r]].
Qed.

(** La réindexation préserve la structure de Heyting, à équivalence près. *)
Lemma reidx_imp_peq {X Y} (f : X ~> Y) (p q : pred H Y) :
  reidx f (pimp p q) ≡ pimp (reidx f p) (reidx f q).
Proof. apply reidx_imp. Qed.

Lemma reidx_and_peq {X Y} (f : X ~> Y) (p q : pred H Y) :
  reidx f (pand p q) ≡ pand (reidx f p) (reidx f q).
Proof.
  split; [|apply reidx_and].
  apply and_intro; apply reidx_mono; [apply and_l|apply and_r].
Qed.

Lemma reidx_or_peq {X Y} (f : X ~> Y) (p q : pred H Y) :
  reidx f (por p q) ≡ por (reidx f p) (reidx f q).
Proof.
  split; [apply reidx_or|].
  apply or_elim; apply reidx_mono; [apply or_l|apply or_r].
Qed.

Lemma reidx_top_peq {X Y} (f : X ~> Y) : reidx f (ptop (X := Y)) ≡ ptop.
Proof. split; [apply top_max|apply reidx_top]. Qed.

Lemma reidx_bot_peq {X Y} (f : X ~> Y) : reidx f (pbot (X := Y)) ≡ pbot.
Proof. split; [apply reidx_bot|apply bot_min]. Qed.

End Equiv.

Arguments peq {C H X} p q.

(** ** Propriétés des triposes *)

Section TriposFacts.
Context {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}.
Context (Tr : tripos C).

Local Notation H := (tp_hd Tr).
Local Notation "p ≤ q" := (ple (h := H) p q) (at level 70).
Local Notation "p ≡ q" := (peq (H := H) p q) (at level 70).
Local Notation all := (tp_all Tr).
Local Notation ex := (tp_ex Tr).

Lemma all_counit {X Y} (p : pred H (X × Y)) : reidx exl (all X Y p) ≤ p.
Proof. apply (tp_all_adj _ Tr), ple_refl. Qed.

Lemma ex_unit {X Y} (p : pred H (X × Y)) : p ≤ reidx exl (ex X Y p).
Proof. apply (tp_ex_adj _ Tr), ple_refl. Qed.

Lemma all_mono {X Y} (p q : pred H (X × Y)) : p ≤ q -> all X Y p ≤ all X Y q.
Proof. intros Hpq. apply (tp_all_adj _ Tr). eapply ple_trans; [apply all_counit|exact Hpq]. Qed.

Lemma ex_mono {X Y} (p q : pred H (X × Y)) : p ≤ q -> ex X Y p ≤ ex X Y q.
Proof. intros Hpq. apply (tp_ex_adj _ Tr). eapply ple_trans; [exact Hpq|apply ex_unit]. Qed.

Lemma all_peq {X Y} (p q : pred H (X × Y)) : p ≡ q -> all X Y p ≡ all X Y q.
Proof. intros [H1 H2]; split; apply all_mono; assumption. Qed.

Lemma ex_peq {X Y} (p q : pred H (X × Y)) : p ≡ q -> ex X Y p ≡ ex X Y q.
Proof. intros [H1 H2]; split; apply ex_mono; assumption. Qed.

(** Le sens « facile » de Beck–Chevalley. *)
Lemma all_bc_r {X X' Y} (f : X' ~> X) (p : pred H (X × Y)) :
  reidx f (all X Y p) ≤ all X' Y (reidx (first f) p).
Proof.
  apply (tp_all_adj _ Tr).
  apply (ple_trans _ (reidx (first f) (reidx exl (all X Y p)))).
  - eapply ple_trans; [apply reidx_comp|].
    eapply ple_trans; [apply reidx_proper; symmetry; apply exl_first|]. apply reidx_comp.
  - apply reidx_mono, all_counit.
Qed.

Lemma ex_bc_l {X X' Y} (f : X' ~> X) (p : pred H (X × Y)) :
  ex X' Y (reidx (first f) p) ≤ reidx f (ex X Y p).
Proof.
  apply (tp_ex_adj _ Tr).
  apply (ple_trans _ (reidx (first f) (reidx exl (ex X Y p)))).
  - apply reidx_mono, ex_unit.
  - eapply ple_trans; [apply reidx_comp|].
    eapply ple_trans; [apply reidx_proper, exl_first|]. apply reidx_comp.
Qed.

Lemma all_bc {X X' Y} (f : X' ~> X) (p : pred H (X × Y)) :
  reidx f (all X Y p) ≡ all X' Y (reidx (first f) p).
Proof. split; [apply all_bc_r|apply (tp_all_bc _ Tr)]. Qed.

Lemma ex_bc {X X' Y} (f : X' ~> X) (p : pred H (X × Y)) :
  reidx f (ex X Y p) ≡ ex X' Y (reidx (first f) p).
Proof. split; [apply (tp_ex_bc _ Tr)|apply ex_bc_l]. Qed.

(** ⊤ ≤ ∀p dès que ⊤ ≤ p. *)
Lemma all_top {X Y} (p : pred H (X × Y)) : ptop ≤ p -> ptop ≤ all X Y p.
Proof. intros Hp. apply (tp_all_adj _ Tr). eapply ple_trans; [apply top_max|exact Hp]. Qed.

(** Le prédicat générique. *)
Lemma chi_peq {X} (p : pred H X) : reidx (tp_chi Tr p) (tp_sig Tr) ≡ p.
Proof. split; [apply (tp_chi_l _ Tr)|apply (tp_chi_r _ Tr)]. Qed.

(** *** L'égalité avec paramètres

    Au-dessus de (X × A) × A, E(x₁, x₀) := ⟨x₁, x₀⟩*(E_A) est le plus petit
    prédicat vrai le long de ⟨id, x₀⟩ : X × A → (X × A) × A. On quantifie
    universellement sur X le prédicat à majorer, ce qui le ramène à A × A. *)

Section Param.
Context {X A : obj[C]}.

(** ((x, a), b) ↦ ((a, b), x) et ((a, b), x) ↦ ((x, a), b). *)
Definition unsh : (X × A) × A ~> (A × A) × X := ((exr ∘ exl) △ exr) △ (exl ∘ exl).
Definition sh : (A × A) × X ~> (X × A) × A := (exr △ (exl ∘ exl)) △ (exr ∘ exl).
Definition swp : A × X ~> X × A := exr △ exl.

Lemma sh_unsh : sh ∘ unsh ≈ id.
Proof. unfold sh, unsh. apply prod_ext; [apply prod_ext|]; cnorm; reflexivity. Qed.

Lemma exl_unsh : exl ∘ unsh ≈ (exr ∘ exl) △ exr.
Proof. unfold unsh. apply exl_fork. Qed.

Lemma sh_first_diag : sh ∘ first (id △ id) ≈ (id △ exr) ∘ swp.
Proof. unfold sh, swp, first. apply prod_ext; [apply prod_ext|]; cnorm; reflexivity. Qed.

End Param.

Theorem eq_least_param {X A} (q : pred H ((X × A) × A)) :
  ptop ≤ reidx (id △ exr) q -> reidx ((exr ∘ exl) △ exr) (tp_eq Tr A) ≤ q.
Proof.
  intros Hq.
  set (q' := all (A × A) X (reidx sh q)).
  assert (Hd : ptop ≤ reidx (id △ id) q').
  { eapply ple_trans; [|apply (tp_all_bc _ Tr)]. apply all_top.
    eapply ple_trans; [|apply reidx_comp].
    eapply ple_trans; [|apply reidx_proper; symmetry; apply sh_first_diag].
    eapply ple_trans; [|apply reidx_comp].
    eapply ple_trans; [apply (reidx_top _ H swp)|]. apply reidx_mono, Hq. }
  pose proof (tp_eq_least _ Tr A q' Hd) as HE.
  apply (tp_all_adj _ Tr) in HE.
  apply (reidx_mono (h := H) unsh) in HE.
  eapply ple_trans; [|eapply ple_trans; [exact HE|]].
  - eapply ple_trans; [apply reidx_proper; symmetry; apply exl_unsh|]. apply reidx_comp.
  - eapply ple_trans; [apply reidx_comp|].
    eapply ple_trans; [apply reidx_proper, sh_unsh|]. apply reidx_id.
Qed.

Lemma eq_refl_param {X A} : ptop ≤ reidx (id △ exr) (reidx ((exr ∘ exl) △ exr) (tp_eq Tr A) : pred H ((X × A) × A)).
Proof.
  eapply ple_trans; [|apply reidx_comp].
  eapply ple_trans; [|apply reidx_proper with (f := (id △ id) ∘ exr)].
  - eapply ple_trans; [|apply reidx_comp]. eapply ple_trans; [apply (reidx_top _ H exr)|].
    apply reidx_mono, (tp_eq_refl _ Tr).
  - apply prod_ext; cnorm; reflexivity.
Qed.

End TriposFacts.

(** Un tripos est **booléen** si ses fibres le sont. *)
Definition tboolean {C : Category} {CT : @Terminal C} {CC : @Cartesian C} {CL : @Closed C CC}
  (Tr : tripos C) : Prop :=
  forall X (p : pred (tp_hd Tr) X), ple ptop (por p (pimp p pbot)).

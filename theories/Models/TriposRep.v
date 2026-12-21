(** * La présentation représentable d'un tripos

    Un tripos T sur C, avec son objet de vérité Ω et son prédicat générique
    σ ∈ T(Ω), est équivalent au tripos **représentable** dont la fibre
    au-dessus de X est le homset C(X, Ω), préordonné par

        f ⊑ g  ssi  f*σ ≤ g*σ  dans T(X),

    et dont la réindexation est la précomposition. Les connecteurs
    propositionnels y sont donnés par des opérations **internes** sur Ω
    (∧_Ω := χ(π₁*σ ∧ π₂*σ) : Ω × Ω → Ω, etc.) composées point à point,
    ∀, ∃, = par χ. Le prédicat générique est id_Ω et χ est l'identité.

    Les deux sens de l'équivalence sont χ : T(X) → C(X, Ω) et
    (−)*σ : C(X, Ω) → T(X). Ce sont des isomorphismes de préordres à ≡ près,
    naturels en X, et ils préservent toute la structure
    ([tripos_rep_equiv], [toP_and], [toP_all], ...).

    Conséquence pour la sémantique : un tripos est entièrement décrit par
    C, l'objet Ω, le préordre sur les homsets C(X, Ω) et les opérations
    (internes ou non) sur Ω. C'est l'idée « interpréter P par Ω, puis
    définir la fibre au-dessus de X par exponentiation/homsets ». *)

From Category Require Import Lib Theory.Category Structure.Terminal Structure.Cartesian.
From SF.Models Require Import Hyperdoctrine Tripos.

Set Default Proof Using "All".

Section Rep.
Context {C : Category} {CT : @Terminal C} {CC : @Cartesian C}.
Context (Tr : tripos C).

Local Notation H := (tp_hd Tr).
Local Notation Om := (tp_Om Tr).
Local Notation sig := (tp_sig Tr).
Local Notation chi := (tp_chi Tr).
Local Notation "p ≤ q" := (ple (h := H) p q) (at level 70).
Local Notation "p ≡ q" := (peq (H := H) p q) (at level 70).

(** ** Le préordre sur C(X, Ω) *)

Definition toP {X} (f : X ~> Om) : pred H X := reidx f sig.

Definition rle {X} (f g : X ~> Om) : Prop := toP f ≤ toP g.
Definition req {X} (f g : X ~> Om) : Prop := rle f g /\ rle g f.

Lemma toP_chi {X} (p : pred H X) : toP (chi p) ≡ p.
Proof. apply chi_peq. Qed.

Lemma chi_toP {X} (f : X ~> Om) : req (chi (toP f)) f.
Proof. apply chi_peq. Qed.

Lemma toP_comp {X Y} (f : Y ~> Om) (h : X ~> Y) : toP (f ∘ h) ≡ reidx h (toP f).
Proof. apply reidx_comp_peq. Qed.

Lemma toP_proper {X} (f g : X ~> Om) : f ≈ g -> toP f ≡ toP g.
Proof. apply reidx_eqv. Qed.

Lemma toP_id : toP (id (x := Om)) ≡ sig.
Proof. apply reidx_id_peq. Qed.

Lemma rle_iff_of {X} (f g : X ~> Om) p q : toP f ≡ p -> toP g ≡ q -> (rle f g <-> p ≤ q).
Proof.
  intros [E1 E2] [E3 E4]. unfold rle. split; intros Hle.
  - eapply ple_trans; [exact E2|]. eapply ple_trans; [exact Hle|exact E3].
  - eapply ple_trans; [exact E1|]. eapply ple_trans; [exact Hle|exact E4].
Qed.

Lemma rle_of {X} (f g : X ~> Om) p q : toP f ≡ p -> toP g ≡ q -> p ≤ q -> rle f g.
Proof. intros E1 E2. apply (rle_iff_of f g p q E1 E2). Qed.

(** χ reflète et préserve l'ordre, et commute à la réindexation. *)
Lemma chi_le_iff {X} (p q : pred H X) : p ≤ q <-> rle (chi p) (chi q).
Proof. symmetry. apply rle_iff_of; apply toP_chi. Qed.

Lemma chi_reidx {X Y} (h : X ~> Y) (p : pred H Y) : req (chi (reidx h p)) (chi p ∘ h).
Proof.
  assert (E : toP (chi p ∘ h) ≡ reidx h p).
  { eapply peq_trans; [apply toP_comp|]. apply reidx_peq, toP_chi. }
  split.
  - eapply rle_of; [apply toP_chi|exact E|apply ple_refl].
  - eapply rle_of; [exact E|apply toP_chi|apply ple_refl].
Qed.

(** ** Les opérations internes sur Ω *)

Definition topO : 1 ~> Om := chi (ptop (X := 1)).
Definition botO : 1 ~> Om := chi (pbot (X := 1)).
Definition andO : Om × Om ~> Om := chi (pand (reidx exl sig) (reidx exr sig)).
Definition orO : Om × Om ~> Om := chi (por (reidx exl sig) (reidx exr sig)).
Definition impO : Om × Om ~> Om := chi (pimp (reidx exl sig) (reidx exr sig)).

Lemma toP_const (c : pred H 1) {X} : toP (chi c ∘ one (x := X)) ≡ reidx one c.
Proof. eapply peq_trans; [apply toP_comp|]. apply reidx_peq, toP_chi. Qed.

Lemma toP_top {X} : toP (topO ∘ one (x := X)) ≡ ptop.
Proof. eapply peq_trans; [apply toP_const|]. apply reidx_top_peq. Qed.

Lemma toP_bot {X} : toP (botO ∘ one (x := X)) ≡ pbot.
Proof. eapply peq_trans; [apply toP_const|]. apply reidx_bot_peq. Qed.

Lemma toP_fork_l {X} (f g : X ~> Om) : reidx (f △ g) (reidx exl sig) ≡ toP f.
Proof. apply peq_sym, reidx_along. symmetry; apply exl_fork. Qed.

Lemma toP_fork_r {X} (f g : X ~> Om) : reidx (f △ g) (reidx exr sig) ≡ toP g.
Proof. apply peq_sym, reidx_along. symmetry; apply exr_fork. Qed.

(** Un opérateur binaire stable par réindexation est représenté par son
    opération interne sur Ω. *)
Lemma toP_binop (op : forall X, pred H X -> pred H X -> pred H X)
  (Hn : forall X Y (h : X ~> Y) p q, reidx h (op Y p q) ≡ op X (reidx h p) (reidx h q))
  (Hp : forall X (p p' q q' : pred H X), p ≡ p' -> q ≡ q' -> op X p q ≡ op X p' q')
  {X} (f g : X ~> Om) :
  toP (chi (op _ (reidx exl sig) (reidx exr sig)) ∘ (f △ g)) ≡ op X (toP f) (toP g).
Proof.
  eapply peq_trans; [apply toP_comp|].
  eapply peq_trans; [apply reidx_peq, toP_chi|].
  eapply peq_trans; [apply Hn|].
  apply Hp; [apply toP_fork_l|apply toP_fork_r].
Qed.

Lemma toP_and {X} (f g : X ~> Om) : toP (andO ∘ (f △ g)) ≡ pand (toP f) (toP g).
Proof. apply (toP_binop (fun X => pand)); intros; [apply reidx_and_peq|apply and_peq; assumption]. Qed.

Lemma toP_or {X} (f g : X ~> Om) : toP (orO ∘ (f △ g)) ≡ por (toP f) (toP g).
Proof. apply (toP_binop (fun X => por)); intros; [apply reidx_or_peq|apply or_peq; assumption]. Qed.

Lemma toP_imp {X} (f g : X ~> Om) : toP (impO ∘ (f △ g)) ≡ pimp (toP f) (toP g).
Proof. apply (toP_binop (fun X => pimp)); intros; [apply reidx_imp_peq|apply imp_peq; assumption]. Qed.

(** Quantificateurs et égalité : par χ. *)
Definition allR X Y (f : X × Y ~> Om) : X ~> Om := chi (tp_all Tr X Y (toP f)).
Definition exR X Y (f : X × Y ~> Om) : X ~> Om := chi (tp_ex Tr X Y (toP f)).
Definition eqR A : A × A ~> Om := chi (tp_eq Tr A).

Lemma toP_all {X Y} (f : X × Y ~> Om) : toP (allR X Y f) ≡ tp_all Tr X Y (toP f).
Proof. apply toP_chi. Qed.

Lemma toP_ex {X Y} (f : X × Y ~> Om) : toP (exR X Y f) ≡ tp_ex Tr X Y (toP f).
Proof. apply toP_chi. Qed.

Lemma toP_eq A : toP (eqR A) ≡ tp_eq Tr A.
Proof. apply toP_chi. Qed.

(** ** Le tripos représentable *)

Section Fields.
Context {X : obj[C]}.
Implicit Types f g r : X ~> Om.

Lemma r_refl f : rle f f.
Proof. apply ple_refl. Qed.

Lemma r_trans f g r : rle f g -> rle g r -> rle f r.
Proof. apply ple_trans. Qed.

Lemma r_top_max f : rle f (topO ∘ one).
Proof. eapply rle_of; [apply peq_refl|apply toP_top|apply top_max]. Qed.

Lemma r_bot_min f : rle (botO ∘ one) f.
Proof. eapply rle_of; [apply toP_bot|apply peq_refl|apply bot_min]. Qed.

Lemma r_and_l f g : rle (andO ∘ (f △ g)) f.
Proof. eapply rle_of; [apply toP_and|apply peq_refl|apply and_l]. Qed.

Lemma r_and_r f g : rle (andO ∘ (f △ g)) g.
Proof. eapply rle_of; [apply toP_and|apply peq_refl|apply and_r]. Qed.

Lemma r_and_intro f g r : rle r f -> rle r g -> rle r (andO ∘ (f △ g)).
Proof. intros H1 H2. eapply rle_of; [apply peq_refl|apply toP_and|apply and_intro; assumption]. Qed.

Lemma r_or_l f g : rle f (orO ∘ (f △ g)).
Proof. eapply rle_of; [apply peq_refl|apply toP_or|apply or_l]. Qed.

Lemma r_or_r f g : rle g (orO ∘ (f △ g)).
Proof. eapply rle_of; [apply peq_refl|apply toP_or|apply or_r]. Qed.

Lemma r_or_elim f g r : rle f r -> rle g r -> rle (orO ∘ (f △ g)) r.
Proof. intros H1 H2. eapply rle_of; [apply toP_or|apply peq_refl|apply or_elim; assumption]. Qed.

Lemma r_imp_adj f g r : rle (andO ∘ (r △ f)) g <-> rle r (impO ∘ (f △ g)).
Proof.
  rewrite (rle_iff_of _ _ _ _ (toP_and r f) (peq_refl (toP g))).
  rewrite (rle_iff_of _ _ _ _ (peq_refl (toP r)) (toP_imp f g)).
  apply imp_adj.
Qed.

End Fields.

Section ReidxFields.
Context {X Y : obj[C]} (h : X ~> Y).

Lemma r_reidx_proper (h' : X ~> Y) (f : Y ~> Om) : h ≈ h' -> rle (f ∘ h) (f ∘ h').
Proof. intros E. apply toP_proper. rewrite E. reflexivity. Qed.

Lemma r_reidx_mono (f g : Y ~> Om) : rle f g -> rle (f ∘ h) (g ∘ h).
Proof. intros Hle. eapply rle_of; [apply toP_comp|apply toP_comp|apply reidx_mono, Hle]. Qed.

Lemma r_reidx_top : rle (topO ∘ one) ((topO ∘ one) ∘ h).
Proof.
  eapply rle_of; [apply toP_top| |apply ple_refl].
  eapply peq_trans; [apply toP_comp|]. eapply peq_trans; [apply reidx_peq, toP_top|].
  apply reidx_top_peq.
Qed.

Lemma r_reidx_bot : rle ((botO ∘ one) ∘ h) (botO ∘ one).
Proof.
  eapply rle_of; [|apply toP_bot|apply ple_refl].
  eapply peq_trans; [apply toP_comp|]. eapply peq_trans; [apply reidx_peq, toP_bot|].
  apply reidx_bot_peq.
Qed.

(** Pour les connecteurs binaires : les deux côtés valent op (h*f*σ) (h*g*σ). *)
Lemma toP_op_after (o : Om × Om ~> Om) (op : forall X, pred H X -> pred H X -> pred H X)
  (Ho : forall Z (f g : Z ~> Om), toP (o ∘ (f △ g)) ≡ op Z (toP f) (toP g))
  (Hn : forall X Y (h : X ~> Y) p q, reidx h (op Y p q) ≡ op X (reidx h p) (reidx h q))
  (Hp : forall X (p p' q q' : pred H X), p ≡ p' -> q ≡ q' -> op X p q ≡ op X p' q')
  (f g : Y ~> Om) :
  toP ((o ∘ (f △ g)) ∘ h) ≡ toP (o ∘ ((f ∘ h) △ (g ∘ h))).
Proof.
  eapply peq_trans; [apply toP_comp|].
  eapply peq_trans; [apply reidx_peq, Ho|].
  eapply peq_trans; [apply Hn|].
  apply peq_sym. eapply peq_trans; [apply Ho|].
  apply Hp; apply toP_comp.
Qed.

Lemma r_reidx_and (f g : Y ~> Om) : rle (andO ∘ ((f ∘ h) △ (g ∘ h))) ((andO ∘ (f △ g)) ∘ h).
Proof.
  apply (proj2 (toP_op_after andO (fun X => pand) (@toP_and)
                  (fun X Y => reidx_and_peq) (fun X p p' q q' => and_peq p p' q q') f g)).
Qed.

Lemma r_reidx_or (f g : Y ~> Om) : rle ((orO ∘ (f △ g)) ∘ h) (orO ∘ ((f ∘ h) △ (g ∘ h))).
Proof.
  apply (proj1 (toP_op_after orO (fun X => por) (@toP_or)
                  (fun X Y => reidx_or_peq) (fun X p p' q q' => or_peq p p' q q') f g)).
Qed.

Lemma r_reidx_imp (f g : Y ~> Om) :
  rle ((impO ∘ (f △ g)) ∘ h) (impO ∘ ((f ∘ h) △ (g ∘ h))) /\
  rle (impO ∘ ((f ∘ h) △ (g ∘ h))) ((impO ∘ (f △ g)) ∘ h).
Proof.
  apply (toP_op_after impO (fun X => pimp) (@toP_imp)
           (fun X Y => reidx_imp_peq) (fun X p p' q q' => imp_peq p p' q q') f g).
Qed.

End ReidxFields.

Lemma r_reidx_id {X} (f : X ~> Om) : rle (f ∘ id) f /\ rle f (f ∘ id).
Proof. apply toP_proper, id_right. Qed.

Lemma r_reidx_comp {X Y Z} (h : Y ~> Z) (k : X ~> Y) (f : Z ~> Om) :
  rle (f ∘ (h ∘ k)) ((f ∘ h) ∘ k) /\ rle ((f ∘ h) ∘ k) (f ∘ (h ∘ k)).
Proof. apply toP_proper, comp_assoc. Qed.

Definition rep_hd : hyperdoctrine C :=
  Build_hyperdoctrine C (fun X => X ~> Om) (@rle) (@r_refl) (@r_trans)
    (fun X => topO ∘ one) (fun X => botO ∘ one)
    (fun X f g => andO ∘ (f △ g)) (fun X f g => orO ∘ (f △ g)) (fun X f g => impO ∘ (f △ g))
    (@r_top_max) (@r_bot_min) (@r_and_l) (@r_and_r) (@r_and_intro)
    (@r_or_l) (@r_or_r) (@r_or_elim) (@r_imp_adj)
    (fun X Y h f => f ∘ h)
    (fun X Y h h' f E => r_reidx_proper h h' f E)
    (fun X Y h f g Hle => r_reidx_mono h f g Hle)
    (@r_reidx_id) (@r_reidx_comp)
    (fun X Y h => r_reidx_top h) (fun X Y h => r_reidx_bot h)
    (fun X Y h f g => r_reidx_and h f g) (fun X Y h f g => r_reidx_or h f g)
    (fun X Y h f g => r_reidx_imp h f g).

(** Les champs propres au tripos. *)

Lemma r_all_adj X Y (q : X ~> Om) (f : X × Y ~> Om) : rle (q ∘ exl) f <-> rle q (allR X Y f).
Proof.
  rewrite (rle_iff_of _ _ _ _ (toP_comp q exl) (peq_refl (toP f))).
  rewrite (rle_iff_of _ _ _ _ (peq_refl (toP q)) (toP_all f)).
  apply (tp_all_adj _ Tr).
Qed.

Lemma r_ex_adj X Y (f : X × Y ~> Om) (q : X ~> Om) : rle (exR X Y f) q <-> rle f (q ∘ exl).
Proof.
  rewrite (rle_iff_of _ _ _ _ (toP_ex f) (peq_refl (toP q))).
  rewrite (rle_iff_of _ _ _ _ (peq_refl (toP f)) (toP_comp q exl)).
  apply (tp_ex_adj _ Tr).
Qed.

Lemma r_all_bc X X' Y (h : X' ~> X) (f : X × Y ~> Om) :
  rle (allR X' Y (f ∘ first h)) (allR X Y f ∘ h).
Proof.
  eapply rle_of.
  - eapply peq_trans; [apply toP_all|]. apply all_peq, toP_comp.
  - eapply peq_trans; [apply toP_comp|]. apply reidx_peq, toP_all.
  - apply (tp_all_bc _ Tr).
Qed.

Lemma r_ex_bc X X' Y (h : X' ~> X) (f : X × Y ~> Om) :
  rle (exR X Y f ∘ h) (exR X' Y (f ∘ first h)).
Proof.
  eapply rle_of.
  - eapply peq_trans; [apply toP_comp|]. apply reidx_peq, toP_ex.
  - eapply peq_trans; [apply toP_ex|]. apply ex_peq, toP_comp.
  - apply (tp_ex_bc _ Tr).
Qed.

Lemma r_eq_refl A : rle (topO ∘ one) (eqR A ∘ (id △ id)).
Proof.
  eapply rle_of; [apply toP_top| |apply (tp_eq_refl _ Tr)].
  eapply peq_trans; [apply toP_comp|]. apply reidx_peq, toP_eq.
Qed.

Lemma r_eq_least A (q : A × A ~> Om) : rle (topO ∘ one) (q ∘ (id △ id)) -> rle (eqR A) q.
Proof.
  intros Hq. eapply rle_of; [apply toP_eq|apply peq_refl|].
  apply (tp_eq_least _ Tr).
  apply (rle_iff_of _ _ _ _ toP_top (toP_comp q (id △ id))) in Hq. exact Hq.
Qed.

Lemma r_chi_l X (f : X ~> Om) : rle (id ∘ f) f.
Proof. exact (proj1 (toP_proper (id ∘ f) f (id_left f))). Qed.

Lemma r_chi_r X (f : X ~> Om) : rle f (id ∘ f).
Proof. exact (proj1 (toP_proper f (id ∘ f) (symmetry (id_left f)))). Qed.

(** **Le tripos représentable** : fibres C(X, Ω), σ = id_Ω, χ = identité. *)
Definition rep_tripos : tripos C :=
  Build_tripos C CT CC rep_hd allR exR r_all_adj r_ex_adj r_all_bc r_ex_bc
    eqR r_eq_refl r_eq_least Om (id (x := Om)) (fun X f => f) r_chi_l r_chi_r.

(** ** L'équivalence

    χ : T(X) → C(X, Ω) et toP = (−)*σ : C(X, Ω) → T(X) sont inverses à ≡
    près, monotones dans les deux sens, naturels en X (la réindexation du
    tripos représentable est la précomposition), et toP préserve toute la
    structure. *)
Theorem tripos_rep_equiv :
  (forall X (p : pred H X), toP (chi p) ≡ p) /\
  (forall X (f : X ~> Om), req (chi (toP f)) f) /\
  (forall X (p q : pred H X), p ≤ q <-> rle (chi p) (chi q)) /\
  (forall X (f g : X ~> Om), rle f g <-> toP f ≤ toP g) /\
  (forall X Y (h : X ~> Y) (f : Y ~> Om), toP (f ∘ h) ≡ reidx h (toP f)) /\
  (forall X Y (h : X ~> Y) (p : pred H Y), req (chi (reidx h p)) (chi p ∘ h)) /\
  toP (id (x := Om)) ≡ sig.
Proof.
  split; [intros; apply toP_chi|].
  split; [intros; apply chi_toP|].
  split; [intros; apply chi_le_iff|].
  split; [intros; reflexivity|].
  split; [intros; apply toP_comp|].
  split; [intros; apply chi_reidx|].
  apply toP_id.
Qed.

End Rep.

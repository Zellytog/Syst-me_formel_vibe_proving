(** * Pré-assemblées d'un cadre d'évidence

    Pour un cadre F (de propositions Φ), la catégorie [PA F] :
    - un objet est un setoïde X (l'« ensemble » sous-jacent, comparé par
      l'égalité du métalangage) muni d'un prédicat d'existence
      E : X → Φ qui respecte cette égalité ;
    - un morphisme est une fonction (respectueuse) **totale** et **suivie** :
      il existe e tel que E(x) —e→ E'(f x) pour tout x ;
    - deux morphismes sont égaux s'ils le sont point par point, pour
      l'égalité du métalangage.

    C'est la catégorie des pré-assemblées, mais avec l'égalité méta des
    morphismes au lieu de l'égalité interne de Kleene ~ (le quotient par ~
    viendra ensuite). Avec cette égalité plus fine, [PA F] est **cartésienne
    fermée** pour tout cadre, sans hypothèse : l'exponentielle est
    l'exponentielle *faible* de PreAsm[E], toutes les fonctions avec
    E(f) := ⋀_x (E x ⇒ E'(f x)) ; elle ne devient faible qu'après quotient
    par ~, qui identifie deux fonctions qui ne diffèrent que sur des points
    absurdes. La structure est celle de [PSet], à laquelle on ajoute le
    suivi.

    **Le tripos** ([pa_tripos]) : la fibre au-dessus de (X, E) est formée des
    p : X → Φ respectueux, avec p ≤ q si E(x) ∧ p(x) —e→ q(x) pour tout x
    (même e) ; ∀ et ∃ le long de X × Y → X sont ⋀_y (E y ⇒ ·) et
    ⋁_y (E y ∧ ·) ; l'égalité de Lawvere est l'**égalité de Leibniz**
    x =_L y := ⋀_P (P x ⇒ P y), P parcourant les prédicats respectueux ; le
    prédicat générique est (Φ, ⊤) avec σ = id. L'égalité de Ω est donc celle
    de Leibniz sur Φ, et non l'équivalence : l'extensionnalité
    propositionnelle n'est pas validée en général, pas plus que
    l'extensionnalité des fonctions (deux fonctions qui ne diffèrent que sur
    des points absurdes sont égales point par point *en interne*, mais pas
    égales). *)

From Category Require Import Lib Theory.Category Theory.Isomorphism Instance.Sets
  Structure.Terminal Structure.Cartesian Structure.Cartesian.Closed.
From SF.Models Require Import PSet Frame Hyperdoctrine Tripos CCCGen.

Set Default Proof Using "All".

Section PA.

Context (F : frame).

Local Notation "φ —[ e ]→ ψ" := (fent (F := F) φ e ψ) (at level 70).
Local Notation Φ := (pcar (fprop F)).

(** ** Évidences auxiliaires *)

Definition pe_swap : fev F := e_pair e_snd e_fst.
Lemma pf_swap (φ ψ : Φ) : fand φ ψ —[pe_swap]→ fand ψ φ.
Proof. apply f_pair; [apply f_snd|apply f_fst]. Qed.

Definition pe_mapl (e : fev F) : fev F := e_pair (e_comp e_fst e) e_snd.
Lemma pf_mapl (φ φ' ψ : Φ) e : φ —[e]→ φ' -> fand φ ψ —[pe_mapl e]→ fand φ' ψ.
Proof. intros H. apply f_pair; [eapply f_comp; [apply f_fst|exact H]|apply f_snd]. Qed.

Definition pe_app (e1 e2 : fev F) : fev F := e_comp (e_pair e1 e2) e_eval.
Lemma pf_app (φ ψ χ : Φ) e1 e2 : φ —[e1]→ fimp ψ χ -> φ —[e2]→ ψ -> φ —[pe_app e1 e2]→ χ.
Proof. intros H1 H2. eapply f_comp; [apply f_pair; [exact H1|exact H2]|apply f_eval]. Qed.

Definition pe_ctx_case (e1 e2 : fev F) : fev F :=
  e_comp pe_swap (e_unlam (e_case (e_lam (e_comp pe_swap e1)) (e_lam (e_comp pe_swap e2)))).
Lemma pf_ctx_case (γ φ ψ χ : Φ) e1 e2 :
  fand γ φ —[e1]→ χ -> fand γ ψ —[e2]→ χ -> fand γ (for_ φ ψ) —[pe_ctx_case e1 e2]→ χ.
Proof.
  intros H1 H2. eapply f_comp; [apply pf_swap|]. apply f_unlam. apply f_case.
  - apply f_lam. eapply f_comp; [apply pf_swap|exact H1].
  - apply f_lam. eapply f_comp; [apply pf_swap|exact H2].
Qed.

Definition pe_ctx_exE (e : fev F) : fev F :=
  e_comp pe_swap (e_unlam (e_exE (e_lam (e_comp pe_swap e)))).
Lemma pf_ctx_exE {I : Type} (γ : Φ) (f : I -> Φ) (χ : Φ) e :
  (forall i, fand γ (f i) —[e]→ χ) -> fand γ (fex f) —[pe_ctx_exE e]→ χ.
Proof.
  intros H. eapply f_comp; [apply pf_swap|]. apply f_unlam. apply f_exE. intros i.
  apply f_lam. eapply f_comp; [apply pf_swap|apply H].
Qed.

(** ** Objets et morphismes *)

Record pa := {
  pa_set :> pset;
  pa_E : pa_set -> Φ;
  pa_E_proper : forall x x', x ≡ x' -> pa_E x ≡ pa_E x'
}.

Arguments pa_E {p} x.

Record pa_mor (X Y : pa) := {
  pa_fun :> pmor X Y;
  pa_track : exists e, forall x, pa_E x —[e]→ pa_E (pa_fun x)
}.

Arguments pa_fun {X Y} _.
Arguments pa_track {X Y} _.

Definition pa_eq {X Y} (f g : pa_mor X Y) : Prop := forall x, f x ≡ g x.

Program Definition pa_setoid (X Y : pa) : Setoid (pa_mor X Y) := {| equiv := fun f g => pa_eq f g |}.
Next Obligation.
  constructor.
  - intros f x. apply PSet.peq_refl.
  - intros f g H x. apply PSet.peq_sym, H.
  - intros f g h H1 H2 x. eapply PSet.peq_trans; [apply H1|apply H2].
Qed.

Definition pa_id (X : pa) : pa_mor X X :=
  Build_pa_mor X X (pmor_id X) (ex_intro (fun e => forall x : X, pa_E x —[e]→ pa_E x) e_id (fun x => f_id F _)).

Definition pa_comp {X Y Z} (f : pa_mor Y Z) (g : pa_mor X Y) : pa_mor X Z.
Proof.
  refine (Build_pa_mor X Z (pmor_comp f g) _).
  destruct (pa_track f) as [ef Hf], (pa_track g) as [eg Hg]. exists (e_comp eg ef). intros x.
  eapply f_comp; [apply Hg|apply Hf].
Defined.

Program Instance PA : Category := {
  obj := pa;
  hom := pa_mor;
  homset := pa_setoid;
  id := pa_id;
  compose := fun X Y Z f g => pa_comp f g
}.
Next Obligation.
  intros f f' Hf g g' Hg a. simpl in *. eapply PSet.peq_trans; [apply pfun_proper, Hg|apply Hf].
Qed.
Next Obligation. intros a; apply PSet.peq_refl. Qed.
Next Obligation. intros a; apply PSet.peq_refl. Qed.
Next Obligation. intros a; apply PSet.peq_refl. Qed.
Next Obligation. intros a; apply PSet.peq_refl. Qed.

(** Les homsets sont propositionnels. *)
Lemma pa_prop_homs : prop_homs PA.
Proof. intros X Y f g H. change (pa_eq f g). destruct H as [H]. exact H. Qed.

(** ** Structure cartésienne fermée *)

Definition paunit : pa := {| pa_set := punit; pa_E := fun _ => ftop; pa_E_proper := fun _ _ _ => PSet.peq_refl _ |}.

Definition pa_one (X : pa) : pa_mor X paunit :=
  Build_pa_mor X paunit (Build_pmor X punit (fun _ => tt) (fun _ _ _ => Logic.I))
    (ex_intro (fun e => forall x : X, pa_E x —[e]→ ftop) e_top (fun _ => f_top F _)).

#[export] Program Instance PA_Terminal : @Terminal PA := {
  terminal_obj := paunit;
  one := pa_one
}.
Next Obligation. intros a. exact Logic.I. Qed.

Definition paprod (X Y : pa) : pa.
Proof.
  refine {| pa_set := pprod X Y; pa_E := fun p => fand (pa_E (fst p)) (pa_E (snd p)) |}.
  intros [x y] [x' y'] [H1 H2]. apply fand_proper; apply pa_E_proper; assumption.
Defined.

Definition pa_exl (X Y : pa) : pa_mor (paprod X Y) X :=
  Build_pa_mor (paprod X Y) X (Build_pmor (paprod X Y) X fst (fun p q (H : p ≡ q) => proj1 H))
    (ex_intro (fun e => forall p : paprod X Y, pa_E p —[e]→ pa_E (fst p)) e_fst (fun _ => f_fst F _ _)).

Definition pa_exr (X Y : pa) : pa_mor (paprod X Y) Y :=
  Build_pa_mor (paprod X Y) Y (Build_pmor (paprod X Y) Y snd (fun p q (H : p ≡ q) => proj2 H))
    (ex_intro (fun e => forall p : paprod X Y, pa_E p —[e]→ pa_E (snd p)) e_snd (fun _ => f_snd F _ _)).

Definition pa_fork {X Y Z : pa} (f : pa_mor X Y) (g : pa_mor X Z) : pa_mor X (paprod Y Z).
Proof.
  refine (Build_pa_mor X (paprod Y Z)
            (Build_pmor X (paprod Y Z) (fun x => (f x, g x))
               (fun x x' H => conj (pfun_proper f H) (pfun_proper g H))) _).
  destruct (pa_track f) as [ef Hf], (pa_track g) as [eg Hg]. exists (e_pair ef eg). intros x.
  apply f_pair; [apply Hf|apply Hg].
Defined.

#[export] Program Instance PA_Cartesian : @Cartesian PA := {
  product_obj := paprod;
  fork := @pa_fork;
  exl := pa_exl;
  exr := pa_exr
}.
Next Obligation.
  split.
  - intros E; split; intros a; apply (E a).
  - intros [H1 H2] a; split; [apply H1|apply H2].
Qed.

(** L'exponentielle : toutes les fonctions (respectueuses), avec
    E(f) := ⋀_x (E x ⇒ E'(f x)). *)
Definition paexp (X Y : pa) : pa.
Proof.
  refine {| pa_set := pexp X Y; pa_E := fun f => fall (I := X) (fun x => fimp (pa_E x) (pa_E (f x))) |}.
  intros f g H. apply fall_proper. intros x. apply fimp_proper; [apply PSet.peq_refl|]. apply pa_E_proper, H.
Defined.

Definition pa_curry {X Y Z : pa} (h : pa_mor (paprod X Y) Z) : pa_mor X (paexp Y Z).
Proof.
  refine (Build_pa_mor X (paexp Y Z) (pcurry (X := X) (Y := Y) (Z := Z) h) _).
  destruct (pa_track h) as [eh Hh]. exists (e_gen (e_lam eh)). intros x.
  apply f_gen. intros y. apply f_lam. apply (Hh (x, y)).
Defined.

Definition pa_uncurry {X Y Z : pa} (g : pa_mor X (paexp Y Z)) : pa_mor (paprod X Y) Z.
Proof.
  refine (Build_pa_mor (paprod X Y) Z (puncurry (X := X) (Y := Y) (Z := Z) g) _).
  destruct (pa_track g) as [eg Hg]. exists (pe_app (e_comp e_fst (e_comp eg e_inst)) e_snd). intros [x y].
  apply (pf_app _ (pa_E y)); [|apply f_snd].
  eapply f_comp; [apply f_fst|]. eapply f_comp; [apply Hg|].
  apply (f_inst F _ (fun y0 => fimp (pa_E y0) (pa_E (g x y0))) y).
Defined.

#[export] Program Instance PA_Closed : @Closed PA PA_Cartesian := {
  exponent_obj := paexp;
  exp_iso := fun X Y Z =>
    {| to   := {| morphism := @pa_curry X Y Z |};
       from := {| morphism := @pa_uncurry X Y Z |} |}
}.
Next Obligation. intros u u' E [a b]. apply (E a b). Qed.
Next Obligation. all: try (intros a b; apply PSet.peq_refl); try (intros [a b]; apply PSet.peq_refl). Qed.
Next Obligation. intros [a b]. apply PSet.peq_refl. Qed.
Next Obligation. intros [a b]. apply PSet.peq_refl. Qed.

(** ** Le tripos *)

Record ppred (X : pa) := {
  pp :> X -> Φ;
  pp_proper : forall x x', x ≡ x' -> pp x ≡ pp x'
}.

Arguments pp {X} _ _.
Arguments pp_proper {X} _ {x x'} _.

Definition pple {X} (p q : ppred X) : Prop := exists e, forall x, fand (pa_E x) (p x) —[e]→ q x.

Lemma pple_pt {X} (p q : ppred X) e : (forall x, p x —[e]→ q x) -> pple p q.
Proof. intros H. eexists. intros x. eapply f_comp; [apply f_snd|apply H]. Qed.

Lemma pple_same {X} (p q : ppred X) : (forall x, p x = q x) -> pple p q.
Proof. intros E. apply (pple_pt _ _ e_id). intros x. rewrite E. apply f_id. Qed.

Ltac psame := apply pple_same; intros; reflexivity.

Definition ptop' (X : pa) : ppred X := {| pp := fun _ => ftop; pp_proper := fun _ _ _ => PSet.peq_refl _ |}.
Definition pbot' (X : pa) : ppred X := {| pp := fun _ => fbot; pp_proper := fun _ _ _ => PSet.peq_refl _ |}.

Definition pand' {X} (p q : ppred X) : ppred X :=
  {| pp := fun x => fand (p x) (q x);
     pp_proper := fun x x' H => fand_proper F _ _ _ _ (pp_proper p H) (pp_proper q H) |}.

Definition por' {X} (p q : ppred X) : ppred X :=
  {| pp := fun x => for_ (p x) (q x);
     pp_proper := fun x x' H => for_proper (p x) (p x') (q x) (q x') (pp_proper p H) (pp_proper q H) |}.

Definition pimp' {X} (p q : ppred X) : ppred X :=
  {| pp := fun x => fimp (p x) (q x);
     pp_proper := fun x x' H => fimp_proper F _ _ _ _ (pp_proper p H) (pp_proper q H) |}.

Definition preidx {X Y : pa} (f : pa_mor X Y) (p : ppred Y) : ppred X :=
  {| pp := fun x => p (f x); pp_proper := fun x x' H => pp_proper p (pfun_proper f H) |}.

Definition pa_hd : hyperdoctrine PA.
Proof.
  refine (@Build_hyperdoctrine PA ppred (@pple) _ _
            ptop' pbot' (@pand') (@por') (@pimp') _ _ _ _ _ _ _ _ _
            (fun X Y f p => preidx f p) _ _ _ _ _ _ _ _ _).
  - intros X p. psame.
  - intros X p q r [e1 H1] [e2 H2]. eexists. intros x.
    eapply f_comp; [apply f_pair; [apply f_fst|apply H1]|apply H2].
  - intros X p. apply (pple_pt _ _ e_top). intros x. apply f_top.
  - intros X p. apply (pple_pt _ _ e_inst). intros x. apply f_bot.
  - intros X p q. apply (pple_pt _ _ e_fst). intros x. apply f_fst.
  - intros X p q. apply (pple_pt _ _ e_snd). intros x. apply f_snd.
  - intros X p q r [e1 H1] [e2 H2]. eexists. intros x. apply f_pair; [apply H1|apply H2].
  - intros X p q. apply (pple_pt _ _ e_inl). intros x. apply f_inl.
  - intros X p q. apply (pple_pt _ _ e_inr). intros x. apply f_inr.
  - intros X p q r [e1 H1] [e2 H2]. eexists. intros x. apply pf_ctx_case; [apply H1|apply H2].
  - intros X p q r. split.
    + intros [e H]. eexists. intros x. apply f_lam. eapply f_comp; [|apply H].
      apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|].
      apply f_pair; [eapply f_comp; [apply f_fst|apply f_snd]|apply f_snd].
    + intros [e H]. eexists. intros x. eapply pf_app.
      * eapply f_comp; [|apply H]. apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_fst].
      * eapply f_comp; [apply f_snd|apply f_snd].
  - (* reidx_proper *) intros X Y f g p E. apply (pple_pt _ _ e_id). intros x.
    apply (fent_proper F (p (f x)) (p (f x)) e_id (p (f x)) (p (g x)) (PSet.peq_refl _) (pp_proper p (E x))).
    apply f_id.
  - (* reidx_mono *) intros X Y f p q [e H]. destruct (pa_track f) as [ef Hf].
    eexists. intros x. eapply f_comp; [apply pf_mapl, Hf|apply H].
  - intros X p. split; psame.
  - intros X Y Z f g p. split; psame.
  - intros X Y f. psame.
  - intros X Y f. psame.
  - intros X Y f p q. psame.
  - intros X Y f p q. psame.
  - intros X Y f p q. split; psame.
Defined.

(** *** Quantificateurs *)

Definition pall (X Y : pa) (p : ppred (paprod X Y)) : ppred X.
Proof.
  refine {| pp := fun x : X => fall (I := Y) (fun y => fimp (pa_E y) (p (x, y))) |}.
  intros x x' H. apply fall_proper. intros y. apply fimp_proper; [apply PSet.peq_refl|].
  apply pp_proper. split; [exact H|apply PSet.peq_refl].
Defined.

Definition pexi (X Y : pa) (p : ppred (paprod X Y)) : ppred X.
Proof.
  refine {| pp := fun x : X => fex (I := Y) (fun y => fand (pa_E y) (p (x, y))) |}.
  intros x x' H. apply fex_proper. intros y. apply fand_proper; [apply PSet.peq_refl|].
  apply pp_proper. split; [exact H|apply PSet.peq_refl].
Defined.

(** *** Égalité de Leibniz *)

Definition leibP {A : pa} (a b : A) : Φ := fall (I := ppred A) (fun P => fimp (P a) (P b)).

Definition peqp (A : pa) : ppred (paprod A A).
Proof.
  refine {| pp := fun z : paprod A A => leibP (fst z) (snd z) |}.
  intros [a b] [a' b'] [H1 H2]. apply fall_proper. intros P. cbn [fst snd].
  apply fimp_proper; apply pp_proper; assumption.
Defined.

(** *** Prédicat générique *)

Definition paOm : pa := {| pa_set := fprop F; pa_E := fun _ => ftop; pa_E_proper := fun _ _ _ => PSet.peq_refl _ |}.

Definition psig : ppred paOm := {| pp := fun φ : paOm => (φ : Φ); pp_proper := fun _ _ H => H |}.

Definition pchi {X : pa} (p : ppred X) : pa_mor X paOm :=
  Build_pa_mor X paOm (Build_pmor X (fprop F) (fun x => p x) (fun x x' H => pp_proper p H))
    (ex_intro (fun e => forall x : X, pa_E x —[e]→ ftop) e_top (fun _ => f_top F _)).

Definition pa_tripos : @tripos PA PA_Terminal PA_Cartesian PA_Closed.
Proof.
  refine (@Build_tripos PA PA_Terminal PA_Cartesian PA_Closed pa_hd pall pexi _ _ _ _ peqp _ _ paOm psig (fun X p => pchi p) _ _).
  - (* ∀ *) intros X Y q p. split.
    + intros [e H]. eexists. intros x. apply f_gen. intros y. apply f_lam.
      eapply f_comp; [|apply (H (x, y))]. apply f_pair; [|eapply f_comp; [apply f_fst|apply f_snd]].
      apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|apply f_snd].
    + intros [e H]. eexists. intros [x y]. eapply pf_app; [|eapply f_comp; [apply f_fst|apply f_snd]].
      eapply f_comp; [|apply (f_inst F _ (fun y0 => fimp (pa_E y0) (p (x, y0))) y)].
      eapply f_comp; [|apply H]. apply f_pair; [|apply f_snd]. eapply f_comp; [apply f_fst|apply f_fst].
  - (* ∃ *) intros X Y p q. split.
    + intros [e H]. eexists. intros [x y]. eapply f_comp; [|apply H]. apply f_pair.
      * eapply f_comp; [apply f_fst|apply f_fst].
      * eapply f_comp; [|apply (f_exI _ (fun y0 => fand (pa_E y0) (p (x, y0))) y)].
        apply f_pair; [eapply f_comp; [apply f_fst|apply f_snd]|apply f_snd].
    + intros [e H]. eexists. intros x. apply pf_ctx_exE. intros y.
      eapply f_comp; [|apply (H (x, y))]. apply f_pair; [|eapply f_comp; [apply f_snd|apply f_snd]].
      apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_fst].
  - intros X X' Y f p. psame.
  - intros X X' Y f p. psame.
  - (* réflexivité *) intros A. eexists. intros a. apply f_gen. intros P. apply f_lam, f_snd.
  - (* minimalité : on instancie Leibniz par z ↦ q(a, z) *)
    intros A q [e H]. eexists. intros [a b]. cbn [fst snd].
    pose (Q := {| pp := fun z : A => q ((a, z) : paprod A A) : Φ;
                  pp_proper := fun z z' Hz =>
                    pp_proper q (x := (a, z) : paprod A A) (x' := (a, z') : paprod A A)
                      (conj (PSet.peq_refl a) Hz) |} : ppred A).
    eapply pf_app.
    + eapply f_comp; [apply f_snd|]. apply (f_inst F _ (fun P : ppred A => fimp (P a) (P b)) Q).
    + eapply f_comp; [|apply (H a)]. apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|apply f_top].
  - intros X p. psame.
  - intros X p. psame.
Defined.

End PA.

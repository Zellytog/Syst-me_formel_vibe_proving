(** * La catégorie Q[E] et son tripos

    Pour un cadre d'évidence F (de propositions Φ), la catégorie [QE F] :
    - un objet est un type X muni d'une **égalité interne** ≈ : X → X → Φ,
      symétrique et transitive *uniformément* (une même évidence pour tous
      les points) : une relation d'équivalence partielle à valeurs dans Φ.
      L'existence de x est E(x) := x ≈ x ;
    - un morphisme X → Y est une fonction f **suivie** : il existe e tel
      que x ≈ x' —e→ f x ≈ f x' pour tous x, x' ;
    - deux morphismes sont égaux si E(x) —e→ f x ≈ g x pour tout x, pour
      une même évidence e. C'est une proposition : les homsets sont
      propositionnels ([qe_prop_homs]).

    [QE F] est cartésienne fermée **pour tout cadre**, sans hypothèse ni
    axiome. L'exponentielle a pour support *toutes* les fonctions X → Y, avec
    l'égalité extensionnelle f ≈ g := ⋀_{x, x'} (x ≈ x' ⇒ f x ≈ g x') ; les
    fonctions suivies sont celles qui existent, et c'est l'égalité interne,
    non celle de Rocq, qui rend la curryfication unique : on n'a pas besoin
    de l'extensionnalité fonctionnelle.

    Le **tripos** ([qe_tripos]) : un prédicat sur X est une famille
    p : X → Φ compatible avec ≈ (x ≈ x' ∧ p x —e→ p x') ; l'ordre est
    relatif à l'existence, p ≤ q si E(x) ∧ p x —e→ q x ; les connecteurs
    sont ceux de Φ point par point ; ∀ et ∃ le long de X × Y → X sont
    ⋀_y (E y ⇒ p(x, y)) et ⋁_y (E y ∧ p(x, y)) ; l'égalité de Lawvere est
    l'égalité interne ; le prédicat générique est (Φ, ⇔) avec σ = id.

    Les objets **diagonaux** ([qdiag]) : (X, E) avec x ≈ y := E x ∧ x =_L y
    (égalité de Leibniz de Φ sur X) : ce sont les objets de PreAsm[E]. *)

From Category Require Import Lib Theory.Category Theory.Isomorphism Instance.Sets
  Structure.Terminal Structure.Cartesian Structure.Cartesian.Closed.
From SF.Models Require Import PSet Frame Hyperdoctrine Tripos CCCGen.

Set Default Proof Using "All".

Section QE.

Context (F : frame).

Local Notation "φ —[ e ]→ ψ" := (fent (F := F) φ e ψ) (at level 70).
Local Notation Φ := (pcar (fprop F)).

(** ** Évidences auxiliaires *)

Definition e_swap : fev F := e_pair e_snd e_fst.
Lemma f_swap (φ ψ : Φ) : fand φ ψ —[e_swap]→ fand ψ φ.
Proof. apply f_pair; [apply f_snd|apply f_fst]. Qed.

(** Appliquer une évidence sous le lieur gauche d'une conjonction. *)
Definition e_mapl (e : fev F) : fev F := e_pair (e_comp e_fst e) e_snd.
Lemma f_mapl (φ φ' ψ : Φ) e : φ —[e]→ φ' -> fand φ ψ —[e_mapl e]→ fand φ' ψ.
Proof. intros H. apply f_pair; [eapply f_comp; [apply f_fst|exact H]|apply f_snd]. Qed.

(** Évaluation d'une implication en contexte. *)
Definition e_app (e1 e2 : fev F) : fev F := e_comp (e_pair e1 e2) e_eval.
Lemma f_app (φ ψ χ : Φ) e1 e2 : φ —[e1]→ fimp ψ χ -> φ —[e2]→ ψ -> φ —[e_app e1 e2]→ χ.
Proof. intros H1 H2. eapply f_comp; [apply f_pair; [exact H1|exact H2]|apply f_eval]. Qed.

(** Élimination de ∨ et de ∃ avec un contexte (à gauche). *)
Definition e_ctx_case (e1 e2 : fev F) : fev F :=
  e_comp e_swap (e_unlam (e_case (e_lam (e_comp e_swap e1)) (e_lam (e_comp e_swap e2)))).
Lemma f_ctx_case (γ φ ψ χ : Φ) e1 e2 :
  fand γ φ —[e1]→ χ -> fand γ ψ —[e2]→ χ -> fand γ (for_ φ ψ) —[e_ctx_case e1 e2]→ χ.
Proof.
  intros H1 H2. eapply f_comp; [apply f_swap|]. apply f_unlam. apply f_case.
  - apply f_lam. eapply f_comp; [apply f_swap|exact H1].
  - apply f_lam. eapply f_comp; [apply f_swap|exact H2].
Qed.

Definition e_ctx_exE (e : fev F) : fev F :=
  e_comp e_swap (e_unlam (e_exE (e_lam (e_comp e_swap e)))).
Lemma f_ctx_exE {I : Type} (γ : Φ) (f : I -> Φ) (χ : Φ) e :
  (forall i, fand γ (f i) —[e]→ χ) -> fand γ (fex f) —[e_ctx_exE e]→ χ.
Proof.
  intros H. eapply f_comp; [apply f_swap|]. apply f_unlam. apply f_exE. intros i.
  apply f_lam. eapply f_comp; [apply f_swap|apply H].
Qed.

(** ** Les objets *)

Record qobj := {
  qcar :> Type;
  qeq : qcar -> qcar -> Φ;
  e_qsym : fev F;
  f_qsym : forall x y, qeq x y —[e_qsym]→ qeq y x;
  e_qtr : fev F;
  f_qtr : forall x y z, fand (qeq x y) (qeq y z) —[e_qtr]→ qeq x z
}.

Arguments qeq {q} x y.
Arguments e_qsym {q}.
Arguments e_qtr {q}.

Local Notation "x ≈ᵢ y" := (qeq x y) (at level 65, no associativity).

(** L'existence. *)
Definition qex {X : qobj} (x : X) : Φ := x ≈ᵢ x.

Section ObjFacts.
Context {X : qobj}.

Definition e_qr : fev F := e_comp (e_pair (e_qsym (q := X)) e_id) (e_qtr (q := X)).
Lemma f_qr (x y : X) : x ≈ᵢ y —[e_qr]→ qex y.
Proof. eapply f_comp; [apply f_pair; [apply f_qsym|apply f_id]|apply f_qtr]. Qed.

Definition e_ql : fev F := e_comp (e_pair e_id (e_qsym (q := X))) (e_qtr (q := X)).
Lemma f_ql (x y : X) : x ≈ᵢ y —[e_ql]→ qex x.
Proof. eapply f_comp; [apply f_pair; [apply f_id|apply f_qsym]|apply f_qtr]. Qed.

End ObjFacts.

(** ** Les morphismes *)

Record qmor (X Y : qobj) := {
  qfun :> X -> Y;
  qtrack : exists e, forall x x', x ≈ᵢ x' —[e]→ qfun x ≈ᵢ qfun x'
}.

Arguments qfun {X Y} _ _.
Arguments qtrack {X Y} _.

Definition qmor_eq {X Y} (f g : qmor X Y) : Prop := exists e, forall x, qex x —[e]→ f x ≈ᵢ g x.

Lemma qmor_eq_refl {X Y} (f : qmor X Y) : qmor_eq f f.
Proof. destruct (qtrack f) as [e He]. exists e. intros x. apply He. Qed.

(** Deux morphismes égaux point par point (dans Rocq) sont égaux. *)
Lemma qmor_eq_ext {X Y} (f g : qmor X Y) : (forall x, f x = g x) -> qmor_eq f g.
Proof.
  intros E. destruct (qtrack g) as [e He]. exists e. intros x. rewrite E. apply He.
Qed.

Program Definition qmor_setoid (X Y : qobj) : Setoid (qmor X Y) := {| equiv := fun f g => qmor_eq f g |}.
Next Obligation.
  constructor.
  - intros f. apply qmor_eq_refl.
  - intros f g [e He]. eexists. intros x. eapply f_comp; [apply He|apply f_qsym].
  - intros f g h [e1 H1] [e2 H2]. eexists. intros x.
    eapply f_comp; [apply f_pair; [apply H1|apply H2]|apply f_qtr].
Qed.

Definition qmor_id (X : qobj) : qmor X X :=
  {| qfun := fun x => x; qtrack := ex_intro (fun e => forall x x' : X, x ≈ᵢ x' —[e]→ x ≈ᵢ x') e_id (fun x x' => f_id F _) |}.

Program Definition qmor_comp {X Y Z} (f : qmor Y Z) (g : qmor X Y) : qmor X Z := {| qfun := fun x => f (g x) |}.
Next Obligation.
  destruct (qtrack f) as [ef Hf], (qtrack g) as [eg Hg]. exists (e_comp eg ef). intros x x'.
  eapply f_comp; [apply Hg|apply Hf].
Qed.

Program Instance QE : Category := {
  obj := qobj;
  hom := qmor;
  homset := qmor_setoid;
  id := qmor_id;
  compose := fun X Y Z f g => qmor_comp f g
}.
Next Obligation.
  intros f f' Hf g g' Hg. simpl in *. destruct Hf as [ef Hf], Hg as [eg Hg].
  destruct (qtrack f) as [tf Tf].
  (* f (g x) ≈ f (g' x) ≈ f' (g' x) *)
  eexists. intros a.
  eapply f_comp; [|apply f_qtr]. apply f_pair.
  - eapply f_comp; [apply Hg|apply Tf].
  - eapply f_comp; [apply Hg|]. eapply f_comp; [apply f_qr|apply Hf].
Qed.
Next Obligation. apply qmor_eq_ext; reflexivity. Qed.
Next Obligation. apply qmor_eq_ext; reflexivity. Qed.
Next Obligation. apply qmor_eq_ext; reflexivity. Qed.
Next Obligation. apply qmor_eq_ext; reflexivity. Qed.

(** Les homsets sont propositionnels. *)
Lemma qe_prop_homs : prop_homs QE.
Proof. intros X Y f g H. change (qmor_eq f g). destruct H as [H]. exact H. Qed.

(** ** Objet terminal *)

Definition qunit : qobj := {|
  qcar := unit; qeq := fun _ _ => ftop;
  e_qsym := e_top; f_qsym := fun _ _ => f_top F _;
  e_qtr := e_top; f_qtr := fun _ _ _ => f_top F _
|}.

#[export] Program Instance QE_Terminal : @Terminal QE := {
  terminal_obj := qunit;
  one := fun X => {| qfun := fun _ => tt : qunit; qtrack := ex_intro (fun e => forall x x' : X, x ≈ᵢ x' —[e]→ ftop) e_top (fun _ _ => f_top F _) |}
}.
Next Obligation. exists e_top. intros a. apply f_top. Qed.

(** ** Produits *)

Definition qprod (X Y : qobj) : qobj.
Proof.
  refine {| qcar := X * Y;
            qeq := fun p q => fand (fst p ≈ᵢ fst q) (snd p ≈ᵢ snd q);
            e_qsym := e_pair (e_comp e_fst (e_qsym (q := X))) (e_comp e_snd (e_qsym (q := Y)));
            e_qtr := e_pair (e_comp (e_pair (e_comp e_fst e_fst) (e_comp e_snd e_fst)) (e_qtr (q := X)))
                            (e_comp (e_pair (e_comp e_fst e_snd) (e_comp e_snd e_snd)) (e_qtr (q := Y))) |}.
  - intros p q. apply f_pair; (eapply f_comp; [apply f_fst || apply f_snd|apply f_qsym]).
  - intros p q r. apply f_pair.
    + eapply f_comp; [apply f_pair; (eapply f_comp; [apply f_fst || apply f_snd|apply f_fst])|apply f_qtr].
    + eapply f_comp; [apply f_pair; (eapply f_comp; [apply f_fst || apply f_snd|apply f_snd])|apply f_qtr].
Defined.

#[export] Program Instance QE_Cartesian : @Cartesian QE := {
  product_obj := qprod;
  fork := fun X Y Z f g => {| qfun := fun x => (f x, g x) |};
  exl := fun X Y => {| qfun := fst : qprod X Y -> X; qtrack := ex_intro (fun e => forall p q : qprod X Y, p ≈ᵢ q —[e]→ fst p ≈ᵢ fst q) e_fst (fun _ _ => f_fst F _ _) |};
  exr := fun X Y => {| qfun := snd : qprod X Y -> Y; qtrack := ex_intro (fun e => forall p q : qprod X Y, p ≈ᵢ q —[e]→ snd p ≈ᵢ snd q) e_snd (fun _ _ => f_snd F _ _) |}
}.
Next Obligation.
  destruct (qtrack f) as [ef Hf], (qtrack g) as [eg Hg]. exists (e_pair ef eg). intros a a'.
  apply f_pair; [apply Hf|apply Hg].
Qed.
Next Obligation.
  intros f f' H1 g g' H2. simpl in *. destruct H1 as [e1 H1], H2 as [e2 H2]. exists (e_pair e1 e2). intros a. apply f_pair; [apply H1|apply H2].
Qed.
Next Obligation.
  split.
  - intros He. simpl in *. destruct He as [e He]. split.
    + exists (e_comp e e_fst). intros a. eapply f_comp; [apply He|apply f_fst].
    + exists (e_comp e e_snd). intros a. eapply f_comp; [apply He|apply f_snd].
  - intros [H1 H2]. simpl in *. destruct H1 as [e1 H1], H2 as [e2 H2]. exists (e_pair e1 e2). intros a. apply f_pair; [apply H1|apply H2].
Qed.

(** ** Exponentielles *)

Definition qexp (X Y : qobj) : qobj.
Proof.
  refine {| qcar := X -> Y;
            qeq := fun f g => fall (I := X * X) (fun p => fimp (fst p ≈ᵢ snd p) (f (fst p) ≈ᵢ g (snd p)));
            e_qsym := e_gen (e_lam (e_comp (e_app (e_comp e_fst e_inst) (e_comp e_snd (e_qsym (q := X)))) (e_qsym (q := Y))));
            e_qtr := e_gen (e_lam (e_comp (e_pair (e_app (e_comp e_fst (e_comp e_fst e_inst)) e_snd)
                                                  (e_app (e_comp e_fst (e_comp e_snd e_inst)) (e_comp e_snd (e_qr (X := X)))))
                                          (e_qtr (q := Y)))) |}.
  - intros f g. apply f_gen. intros [x x']. apply f_lam. cbn [fst snd].
    eapply f_comp; [|apply f_qsym].
    eapply f_app.
    + eapply f_comp; [apply f_fst|]. apply (f_inst F _ (fun p => fimp (fst p ≈ᵢ snd p) (f (fst p) ≈ᵢ g (snd p))) (x', x)).
    + eapply f_comp; [apply f_snd|apply f_qsym].
  - intros f g h. apply f_gen. intros [x x']. apply f_lam. cbn [fst snd].
    eapply f_comp; [|apply f_qtr]. apply f_pair.
    + eapply f_app; [|apply f_snd].
      eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|].
      apply (f_inst F _ (fun p => fimp (fst p ≈ᵢ snd p) (f (fst p) ≈ᵢ g (snd p))) (x, x')).
    + eapply f_app.
      * eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_snd|].
        apply (f_inst F _ (fun p => fimp (fst p ≈ᵢ snd p) (g (fst p) ≈ᵢ h (snd p))) (x', x')).
      * eapply f_comp; [apply f_snd|apply f_qr].
Defined.

Program Definition qcurry {X Y Z} (h : qmor (qprod X Y) Z) : qmor X (qexp Y Z) :=
  {| qfun := fun x y => h (x, y) |}.
Next Obligation.
  destruct (qtrack h) as [eh Hh]. exists (e_gen (e_lam eh)). intros x x'.
  apply f_gen. intros [y y']. apply f_lam. apply (Hh (x, y) (x', y')).
Qed.

Program Definition quncurry {X Y Z} (g : qmor X (qexp Y Z)) : qmor (qprod X Y) Z :=
  {| qfun := fun p => g (fst p) (snd p) |}.
Next Obligation.
  destruct (qtrack g) as [eg Hg]. exists (e_app (e_comp e_fst (e_comp eg e_inst)) e_snd). intros [x y] [x' y'].
  cbn [fst snd]. eapply f_app; [|apply f_snd].
  eapply f_comp; [apply f_fst|]. eapply f_comp; [apply Hg|].
  apply (f_inst F _ (fun p => fimp (fst p ≈ᵢ snd p) (g x (fst p) ≈ᵢ g x' (snd p))) (y, y')).
Qed.

#[export] Program Instance QE_Closed : @Closed QE QE_Cartesian := {
  exponent_obj := qexp;
  exp_iso := fun X Y Z =>
    {| to   := {| morphism := @qcurry X Y Z |};
       from := {| morphism := @quncurry X Y Z |} |}
}.
Next Obligation.
  (* qcurry respecte ≈ : h(x, y) ≈ h(x, y') ≈ h'(x, y') *)
  intros h h' He. simpl in *. destruct He as [e He]. destruct (qtrack h) as [th Th].
  eexists.
  intros a. apply f_gen. intros [b b']. apply f_lam. cbn [fst snd].
  eapply f_comp; [|apply f_qtr]. apply f_pair.
  - apply (Th (a, b) (a, b')).
  - eapply f_comp; [apply f_mapr, f_qr|apply (He (a, b'))].
Qed.
Next Obligation.
  (* quncurry respecte ≈ *)
  intros g g' He. simpl in *. destruct He as [e He]. exists (e_app (e_comp e_fst (e_comp e e_inst)) e_snd). intros [a b]. cbn [fst snd].
  eapply f_app; [|apply f_snd].
  eapply f_comp; [apply f_fst|]. eapply f_comp; [apply He|].
  apply (f_inst F _ (fun p => fimp (fst p ≈ᵢ snd p) (g a (fst p) ≈ᵢ g' a (snd p))) (b, b)).
Qed.
Next Obligation. apply qmor_eq_ext; reflexivity. Qed.
Next Obligation. destruct (qtrack x) as [e He]. exists e. intros [a b]. apply He. Qed.
Next Obligation. destruct (qtrack f) as [e He]. exists e. intros [a b]. apply He. Qed.

(** ** Objets usuels *)

(** Un type quelconque, avec l'égalité de Rocq vue dans Φ : [a = b] := ⋁_{_ : a = b} ⊤. *)
Definition qdisc (A : Type) : qobj.
Proof.
  refine {| qcar := A; qeq := fun a b => fex (I := a = b) (fun _ => ftop);
            e_qsym := e_exE e_exI; e_qtr := e_comp e_swap (e_ctx_exE (e_comp e_fst (e_exE e_exI))) |}.
  - intros a b. apply f_exE. intros H. apply (f_exI _ (fun _ : b = a => ftop) (eq_sym H)).
  - intros a b c. eapply f_comp; [apply f_swap|]. apply f_ctx_exE. intros H1.
    eapply f_comp; [apply f_fst|]. apply f_exE. intros H2.
    apply (f_exI _ (fun _ : a = c => ftop) (eq_trans H1 H2)).
Defined.

(** L'égalité de Leibniz de Φ sur un type : x =_L y := ⋀_{P : X → Φ} (P x ⇒ P y). *)
Definition leibT {X : Type} (x y : X) : Φ := fall (I := X -> Φ) (fun P => fimp (P x) (P y)).

Definition e_lrefl : fev F := e_gen (e_lam e_snd).
Lemma f_lrefl {X : Type} (x : X) (φ : Φ) : φ —[e_lrefl]→ leibT x x.
Proof. apply f_gen. intros P. apply f_lam, f_snd. Qed.

(** Les objets **diagonaux** (X, E), objets de PreAsm[E] :
    x ≈ y := E(x) ∧ x =_L y. *)
Definition qdiag (X : Type) (E : X -> Φ) : qobj.
Proof.
  refine {| qcar := X; qeq := fun x y => fand (E x) (leibT x y);
            e_qsym := _; e_qtr := _ |}.
  Unshelve.
  3: exact (e_pair (e_app (e_comp e_snd e_inst) e_fst)
                   (e_app (e_comp e_snd e_inst) (e_const e_lrefl))).
  3: exact (e_pair (e_comp e_fst e_fst)
                   (e_gen (e_lam (e_app (e_comp e_fst (e_comp e_snd (e_comp e_snd e_inst)))
                                        (e_app (e_comp e_fst (e_comp e_fst (e_comp e_snd e_inst))) e_snd))))).
  - intros x y. apply f_pair.
    + eapply f_app; [|apply f_fst]. eapply f_comp; [apply f_snd|]. apply (f_inst F _ (fun P => fimp (P x) (P y)) E).
    + eapply f_app;
        [eapply f_comp; [apply f_snd|]; apply (f_inst F _ (fun P => fimp (P x) (P y)) (fun z => leibT z x))|].
      apply f_const, f_lrefl.
  - intros x y z. apply f_pair.
    + eapply f_comp; [apply f_fst|apply f_fst].
    + apply f_gen. intros P. apply f_lam. eapply f_app.
      * eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_snd|]. eapply f_comp; [apply f_snd|].
        apply (f_inst F _ (fun P => fimp (P y) (P z)) P).
      * eapply f_app; [|apply f_snd].
        eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_snd|].
        apply (f_inst F _ (fun P => fimp (P x) (P y)) P).
Defined.

(** ** Le tripos *)

Record qpred (X : qobj) := {
  qp :> X -> Φ;
  qp_ext : exists e, forall x x', fand (x ≈ᵢ x') (qp x) —[e]→ qp x'
}.

Arguments qp {X} _ _.
Arguments qp_ext {X} _.

(** L'ordre, relatif à l'existence. *)
Definition qle {X} (p q : qpred X) : Prop := exists e, forall x, fand (qex x) (p x) —[e]→ q x.

Lemma qle_pt {X} (p q : qpred X) e : (forall x, p x —[e]→ q x) -> qle p q.
Proof. intros H. eexists. intros x. eapply f_comp; [apply f_snd|apply H]. Qed.

Lemma qle_refl {X} (p : qpred X) : qle p p.
Proof. apply (qle_pt _ _ e_id). intros x. apply f_id. Qed.

Lemma qle_same {X} (p q : qpred X) : (forall x, p x = q x) -> qle p q.
Proof. intros E. apply (qle_pt _ _ e_id). intros x. rewrite E. apply f_id. Qed.

Ltac qsame := apply qle_same; intros; reflexivity.

Definition qtop (X : qobj) : qpred X.
Proof. refine (Build_qpred X (fun _ => ftop) _). eexists. intros x x'. apply f_top. Defined.

Definition qbot (X : qobj) : qpred X.
Proof. refine (Build_qpred X (fun _ => fbot) _). eexists. intros x x'. apply f_snd. Defined.

Definition qand {X} (p q : qpred X) : qpred X.
Proof.
  refine (Build_qpred X (fun x => fand (p x) (q x)) _).
  destruct (qp_ext p) as [ep Hp], (qp_ext q) as [eq Hq].
  eexists. intros x x'. apply f_pair.
  - eapply f_comp; [|apply Hp]. apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_fst].
  - eapply f_comp; [|apply Hq]. apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_snd].
Defined.

Definition qor {X} (p q : qpred X) : qpred X.
Proof.
  refine (Build_qpred X (fun x => for_ (p x) (q x)) _).
  destruct (qp_ext p) as [ep Hp], (qp_ext q) as [eq Hq].
  eexists. intros x x'. apply f_ctx_case.
  - eapply f_comp; [apply Hp|apply f_inl].
  - eapply f_comp; [apply Hq|apply f_inr].
Defined.

Definition qimp {X} (p q : qpred X) : qpred X.
Proof.
  refine (Build_qpred X (fun x => fimp (p x) (q x)) _).
  destruct (qp_ext p) as [ep Hp], (qp_ext q) as [eq Hq].
  eexists. intros x x'. apply f_lam. eapply f_comp; [|apply Hq]. apply f_pair.
  - eapply f_comp; [apply f_fst|apply f_fst].
  - eapply f_app; [eapply f_comp; [apply f_fst|apply f_snd]|].
    eapply f_comp; [|apply Hp]. apply f_pair; [|apply f_snd].
    eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_qsym].
Defined.

Definition qreidx {X Y : qobj} (f : qmor X Y) (p : qpred Y) : qpred X.
Proof.
  refine (Build_qpred X (fun x => p (f x)) _).
  destruct (qtrack f) as [ef Hf], (qp_ext p) as [ep Hp].
  eexists. intros x x'. eapply f_comp; [apply f_mapl, Hf|apply Hp].
Defined.

Definition qe_hd : hyperdoctrine QE.
Proof.
  refine (@Build_hyperdoctrine QE qpred (@qle) _ _
            qtop qbot (@qand) (@qor) (@qimp) _ _ _ _ _ _ _ _ _
            (fun X Y f p => qreidx f p) _ _ _ _ _ _ _ _ _).
  - (* refl *) intros X p. apply qle_refl.
  - (* trans *) intros X p q r [e1 H1] [e2 H2]. eexists. intros x.
    eapply f_comp; [apply f_pair; [apply f_fst|apply H1]|apply H2].
  - (* top *) intros X p. apply (qle_pt _ _ e_top). intros x. apply f_top.
  - (* bot *) intros X p. apply (qle_pt _ _ e_inst). intros x. apply f_bot.
  - (* and_l *) intros X p q. apply (qle_pt _ _ e_fst). intros x. apply f_fst.
  - (* and_r *) intros X p q. apply (qle_pt _ _ e_snd). intros x. apply f_snd.
  - (* and_intro *) intros X p q r [e1 H1] [e2 H2]. eexists. intros x. apply f_pair; [apply H1|apply H2].
  - (* or_l *) intros X p q. apply (qle_pt _ _ e_inl). intros x. apply f_inl.
  - (* or_r *) intros X p q. apply (qle_pt _ _ e_inr). intros x. apply f_inr.
  - (* or_elim *) intros X p q r [e1 H1] [e2 H2]. eexists. intros x. apply f_ctx_case; [apply H1|apply H2].
  - (* imp_adj *) intros X p q r. split.
    + intros [e H]. eexists. intros x. apply f_lam. eapply f_comp; [|apply H].
      apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|].
      apply f_pair; [eapply f_comp; [apply f_fst|apply f_snd]|apply f_snd].
    + intros [e H]. eexists. intros x. eapply f_app.
      * eapply f_comp; [|apply H]. apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_fst].
      * eapply f_comp; [apply f_snd|apply f_snd].
  - (* reidx_proper *) intros X Y f g p E. simpl in E. destruct E as [e E], (qp_ext p) as [ep Hp].
    eexists. intros x. eapply f_comp; [apply f_mapl, E|apply Hp].
  - (* reidx_mono *) intros X Y f p q [e H]. destruct (qtrack f) as [ef Hf].
    eexists. intros x. eapply f_comp; [apply f_mapl, Hf|apply H].
  - (* reidx_id *) intros X p. split; qsame.
  - (* reidx_comp *) intros X Y Z f g p. split; qsame.
  - (* reidx_top *) intros X Y f. qsame.
  - (* reidx_bot *) intros X Y f. qsame.
  - (* reidx_and *) intros X Y f p q. qsame.
  - (* reidx_or *) intros X Y f p q. qsame.
  - (* reidx_imp *) intros X Y f p q. split; qsame.
Defined.

(** *** Quantificateurs *)

Definition qall (X Y : qobj) (p : qpred (qprod X Y)) : qpred X.
Proof.
  refine (Build_qpred X (fun x => fall (I := Y) (fun y => fimp (qex y) (p (x, y)))) _).
  destruct (qp_ext p) as [ep Hp]. eexists. intros x x'. apply f_gen. intros y. apply f_lam.
  eapply f_comp; [|apply (Hp (x, y) (x', y))]. apply f_pair.
  - apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|apply f_snd].
  - eapply f_app; [|apply f_snd]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_snd|].
    apply (f_inst F _ (fun y0 => fimp (qex y0) (p (x, y0))) y).
Defined.

Definition qexi (X Y : qobj) (p : qpred (qprod X Y)) : qpred X.
Proof.
  refine (Build_qpred X (fun x => fex (I := Y) (fun y => fand (qex y) (p (x, y)))) _).
  destruct (qp_ext p) as [ep Hp]. eexists. intros x x'. apply f_ctx_exE. intros y.
  eapply f_comp; [|apply (f_exI _ (fun y0 => fand (qex y0) (p (x', y0))) y)]. apply f_pair.
  - eapply f_comp; [apply f_snd|apply f_fst].
  - eapply f_comp; [|apply (Hp (x, y) (x', y))]. apply f_pair.
    + apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_fst].
    + eapply f_comp; [apply f_snd|apply f_snd].
Defined.

(** *** Égalité et prédicat générique *)

Definition qeqp (A : qobj) : qpred (qprod A A).
Proof.
  refine (Build_qpred (qprod A A) (fun z => fst z ≈ᵢ snd z) _).
  eexists. intros [a b] [a' b']. cbn [fst snd].
  (* a' ≈ a ≈ b ≈ b' *)
  eapply f_comp; [|apply f_qtr]. apply f_pair; [|eapply f_comp; [apply f_fst|apply f_snd]].
  eapply f_comp; [|apply f_qtr]. apply f_pair; [|apply f_snd].
  eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_qsym].
Defined.

Definition qOm : qobj.
Proof.
  refine {| qcar := Φ; qeq := fun φ ψ => fand (fimp φ ψ) (fimp ψ φ);
            e_qsym := e_swap; e_qtr := _ |}.
  Unshelve. 3: exact (e_pair (e_lam (e_app (e_comp e_fst (e_comp e_snd e_fst))
                                         (e_app (e_comp e_fst (e_comp e_fst e_fst)) e_snd)))
                            (e_lam (e_app (e_comp e_fst (e_comp e_fst e_snd))
                                         (e_app (e_comp e_fst (e_comp e_snd e_snd)) e_snd)))).
  - intros φ ψ. apply f_swap.
  - intros φ ψ χ. apply f_pair; apply f_lam.
    + eapply f_app; [eapply f_comp; [apply f_fst|]; eapply f_comp; [apply f_snd|apply f_fst]|].
      eapply f_app; [|apply f_snd]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_fst|apply f_fst].
    + eapply f_app; [eapply f_comp; [apply f_fst|]; eapply f_comp; [apply f_fst|apply f_snd]|].
      eapply f_app; [|apply f_snd]. eapply f_comp; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_snd].
Defined.

Definition qsig : qpred qOm.
Proof.
  refine (Build_qpred qOm (fun φ => φ) _). eexists. intros φ ψ.
  eapply f_app; [|apply f_snd]. eapply f_comp; [apply f_fst|apply f_fst].
Defined.

Definition qchi {X : qobj} (p : qpred X) : qmor X qOm.
Proof.
  refine (Build_qmor X qOm (fun x => p x) _). destruct (qp_ext p) as [ep Hp].
  eexists. intros x x'. apply f_pair; apply f_lam.
  - apply Hp.
  - eapply f_comp; [|apply Hp]. apply f_pair; [|apply f_snd]. eapply f_comp; [apply f_fst|apply f_qsym].
Defined.

Definition qe_tripos : tripos QE.
Proof.
  refine (@Build_tripos QE _ _ _ qe_hd qall qexi _ _ _ _ qeqp _ _ qOm qsig (fun X p => qchi p) _ _).
  - (* ∀ adjoint *) intros X Y q p. split.
    + intros [e H]. eexists. intros x. apply f_gen. intros y. apply f_lam.
      eapply f_comp; [|apply (H (x, y))]. apply f_pair; [|eapply f_comp; [apply f_fst|apply f_snd]].
      apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|apply f_snd].
    + intros [e H]. eexists. intros [x y]. eapply f_app; [|eapply f_comp; [apply f_fst|apply f_snd]].
      eapply f_comp; [|apply (f_inst F _ (fun y0 => fimp (qex y0) (p (x, y0))) y)].
      eapply f_comp; [|apply H]. apply f_pair; [|apply f_snd]. eapply f_comp; [apply f_fst|apply f_fst].
  - (* ∃ adjoint *) intros X Y p q. split.
    + intros [e H]. eexists. intros [x y]. eapply f_comp; [|apply H]. apply f_pair.
      * eapply f_comp; [apply f_fst|apply f_fst].
      * eapply f_comp; [|apply (f_exI _ (fun y0 => fand (qex y0) (p (x, y0))) y)].
        apply f_pair; [eapply f_comp; [apply f_fst|apply f_snd]|apply f_snd].
    + intros [e H]. eexists. intros x. apply f_ctx_exE. intros y.
      eapply f_comp; [|apply (H (x, y))]. apply f_pair; [|eapply f_comp; [apply f_snd|apply f_snd]].
      apply f_pair; [apply f_fst|]. eapply f_comp; [apply f_snd|apply f_fst].
  - (* Beck–Chevalley, ∀ *) intros X X' Y f p. qsame.
  - (* Beck–Chevalley, ∃ *) intros X X' Y f p. qsame.
  - (* réflexivité *) intros A. eexists. intros a. apply f_fst.
  - (* minimalité *) intros A q [e H]. destruct (qp_ext q) as [eq Hq].
    eexists. intros [a b]. cbn [fst snd].
    eapply f_comp; [|apply (Hq (a, a) (a, b))]. apply f_pair.
    + apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|apply f_snd].
    + eapply f_comp; [|apply (H a)]. apply f_pair; [eapply f_comp; [apply f_fst|apply f_fst]|apply f_top].
  - (* χ, ⇒ *) intros X p. qsame.
  - (* χ, ⇐ *) intros X p. qsame.
Defined.

End QE.

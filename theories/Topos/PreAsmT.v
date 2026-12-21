(** * PreAsm[E,T] : les morphismes sont les relations fonctionnelles du tripos

    La catégorie 𝒟 des notes, notée PreAsm[E,T] : la sous-catégorie pleine
    de Set[E] des objets diagonaux, lue directement.

    - **objets** : ceux de [PAP] (setoïdes munis de E : X → Φ respectueux) ;
    - **morphismes** : les relations **internes** R : X × Y → Φ
      (respectueuses), fonctionnelles et totales dans le tripos, uniformément :
      - stricte : R(x,y) ≤ E(x) ∧ E'(y) ;
      - univoque : R(x,y) ∧ R(x,y') ≤ y =_L y' ;
      - totale : E(x) ≤ ∃y. R(x,y) ;
    - **égalité** : l'entraînement mutuel uniforme ;
    - **composition** : (S ∘ R)(x,z) := ∃y. R(x,y) ∧ S(y,z) ;
      **identité** : E(x) ∧ x =_L y.

    **Le foncteur graphe** [PGr] : [PAP] → [PAT] est l'identité sur les
    objets et envoie f sur G_f(x,y) := E(x) ∧ f(x) ≃ y (la formule des
    notes, E(x) ∧ [x ∈ dom f] ∧ fx =_Y y, à ceci près que [x ∈ dom f] est
    contenu dans f(x) ≃ y). Il est **fidèle** ([PGr_faithful]). Il est
    plein exactement quand PreAsm[E] vérifie le **choix unique** : toute
    relation fonctionnelle interne est le graphe d'une fonction partielle
    du métalangage ([unique_choice], [PGr_full_iff]) ; d'après les notes,
    c'est le cas sous (F1)+(F2).

    Aucune hypothèse sur le cadre, aucun axiome. *)

From Category Require Import Lib Theory.Category Theory.Functor Instance.Sets.
From SF.Models Require Import PSet Frame FrameModel PreAsm CCCGen.
From SF.VE Require Import ND.
From SF.Topos Require Import PreAsmP.

Set Default Proof Using "All".

Section PAT.

Context (F : frame).

Local Notation Φ := (pcar (fprop F)).
Local Notation "φ —[ e ]→ ψ" := (fent (F := F) φ e ψ) (at level 70).
Local Notation L := (leib (F := F)).
Local Notation E x := (pa_E F _ x).

Ltac hyp :=
  lazymatch goal with
  | |- fent (fand _ _) _ _ =>
      first [ apply f_snd
            | eapply n_snd; apply f_snd
            | eapply n_fst; apply f_snd
            | apply n_wk; hyp ]
  | |- _ => apply f_id
  end.

(** ** Les relations fonctionnelles *)

Record frel (X Y : pa F) := {
  fr :> X -> Y -> Φ;
  fr_proper : forall x x' y y', x ≡ x' -> y ≡ y' -> fr x y ≡ fr x' y';
  fr_strict : exists e, forall x y, fr x y —[e]→ fand (E x) (E y);
  fr_univ : exists e, forall x y y', fand (fr x y) (fr x y') —[e]→ L y y';
  fr_tot : exists e, forall x, E x —[e]→ fex (fun y : Y => fr x y)
}.

Arguments fr {X Y} _ _ _.
Arguments fr_proper {X Y} _ _ _ _ _ _ _.
Arguments fr_strict {X Y} _.
Arguments fr_univ {X Y} _.
Arguments fr_tot {X Y} _.

(** y ↦ R(x, y) et x ↦ R(x, y) sont des prédicats respectueux. *)
Definition frR {X Y} (R : frel X Y) (x : X) : pmor Y (fprop F) :=
  Build_pmor Y (fprop F) (fun v => R x v) (fun v v' H => fr_proper R x x v v' (PSet.peq_refl x) H).
Definition frL {X Y} (R : frel X Y) (y : Y) : pmor X (fprop F) :=
  Build_pmor X (fprop F) (fun u => R u y) (fun u u' H => fr_proper R u u' y y H (PSet.peq_refl y)).

Definition fr_le {X Y} (R S : frel X Y) : Prop := exists e, forall x y, R x y —[e]→ S x y.
Definition fr_eq {X Y} (R S : frel X Y) : Prop := fr_le R S /\ fr_le S R.

Lemma fr_le_refl {X Y} (R : frel X Y) : fr_le R R.
Proof. exists e_id. intros x y. apply f_id. Qed.

Lemma fr_le_trans {X Y} (R S T : frel X Y) : fr_le R S -> fr_le S T -> fr_le R T.
Proof. intros [e1 H1] [e2 H2]. exists (e_comp e1 e2). intros x y. eapply f_comp; [apply H1|apply H2]. Qed.

(** Pour des relations fonctionnelles totales, une inclusion est une égalité. *)
Lemma fr_le_eq {X Y} (R S : frel X Y) : fr_le R S -> fr_eq R S.
Proof.
  intros H. split; [exact H|]. destruct H as [e H].
  destruct (fr_strict S) as [es Hs]. destruct (fr_tot R) as [et Ht]. destruct (fr_univ S) as [eu Hu].
  eexists. intros x y.
  eapply n_exE; [eapply f_comp; [eapply f_comp; [apply Hs|apply f_fst]|apply Ht]|]. intros y0.
  (* R(x,y0) donne S(x,y0) ; l'univocité de S donne y0 =_L y *)
  change (R x y) with (frR R x y). apply (n_leib (frR R x) y0 y); [|hyp].
  eapply f_comp; [|apply (Hu x y0 y)]. apply f_pair; [|hyp].
  eapply f_comp; [|apply H]. hyp.
Qed.

(** ** Identités et composition *)

Definition frid (X : pa F) : frel X X.
Proof.
  refine (Build_frel X X (fun x y => fand (E x) (L x y)) _ _ _ _).
  - intros x x' y y' Hx Hy. apply fand_proper; [exact (pa_E_proper F X _ _ Hx)|].
    apply leib_proper; assumption.
  - eexists. intros x y. apply f_pair; [apply f_fst|].
    change (E y) with (Epm F X y). apply (n_leib (Epm F X) x y); [apply f_snd|apply f_fst].
  - eexists. intros x y y'. apply (n_trans y x y'); [apply n_sym; hyp|hyp].
  - eexists. intros x. apply (n_exI (fun y => fand (E x) (L x y)) x). apply f_pair; [apply f_id|apply n_refl].
Defined.

Definition frcomp {X Y Z} (S : frel Y Z) (R : frel X Y) : frel X Z.
Proof.
  refine (Build_frel X Z (fun x z => fex (fun y : Y => fand (R x y) (S y z))) _ _ _ _).
  - intros x x' z z' Hx Hz. apply fex_proper. intros y.
    apply fand_proper; [apply (fr_proper R); [exact Hx|apply PSet.peq_refl]|apply (fr_proper S); [apply PSet.peq_refl|exact Hz]].
  - destruct (fr_strict R) as [e1 H1], (fr_strict S) as [e2 H2].
    eexists. intros x z. apply f_exE. intros y. apply f_pair.
    + eapply f_comp; [|apply f_fst]. eapply f_comp; [apply f_fst|apply H1].
    + eapply f_comp; [|apply f_snd]. eapply f_comp; [apply f_snd|apply H2].
  - destruct (fr_univ R) as [e1 H1], (fr_univ S) as [e2 H2].
    eexists. intros x z z'.
    eapply n_exE; [apply f_fst|]. intros y.
    eapply n_exE; [apply n_wk; apply f_snd|]. intros y'.
    eapply f_comp; [|apply (H2 y' z z')]. apply f_pair; [|hyp].
    (* S(y,z) se transporte en S(y',z) le long de y =_L y' *)
    change (S y' z) with (frL S z y'). apply (n_leib (frL S z) y y'); [|hyp].
    eapply f_comp; [|apply (H1 x y y')]. apply f_pair; hyp.
  - destruct (fr_tot R) as [e1 H1], (fr_tot S) as [e2 H2], (fr_strict R) as [e3 H3].
    eexists. intros x.
    eapply n_exE; [apply H1|]. intros y.
    eapply n_exE; [eapply f_comp; [|apply H2]; eapply f_comp; [|apply f_snd];
                   eapply f_comp; [apply f_snd|apply H3]|]. intros z.
    apply (n_exI (fun z => fex (fun y : Y => fand (R x y) (S y z))) z).
    apply (n_exI (fun y => fand (R x y) (S y z)) y). apply f_pair; hyp.
Defined.

Lemma frcomp_resp {X Y Z} (S S' : frel Y Z) (R R' : frel X Y) :
  fr_le R R' -> fr_le S S' -> fr_le (frcomp S R) (frcomp S' R').
Proof.
  intros [e1 H1] [e2 H2]. eexists. intros x z. apply f_exE. intros y.
  apply (n_exI (fun y => fand (R' x y) (S' y z)) y). apply f_pair.
  - eapply f_comp; [apply f_fst|apply H1].
  - eapply f_comp; [apply f_snd|apply H2].
Qed.

Lemma frcomp_id_l {X Y} (R : frel X Y) : fr_le (frcomp (frid Y) R) R.
Proof.
  eexists. intros x z. apply f_exE. intros y.
  change (R x z) with (frR R x z). apply (n_leib (frR R x) y z); [|apply f_fst].
  eapply f_comp; [apply f_snd|apply f_snd].
Qed.

Lemma frcomp_id_r {X Y} (R : frel X Y) : fr_le (frcomp R (frid X)) R.
Proof.
  eexists. intros x z. apply f_exE. intros y.
  change (R x z) with (frL R z x). apply (n_leib (frL R z) y x); [|apply f_snd].
  apply n_sym. eapply f_comp; [apply f_fst|apply f_snd].
Qed.

Lemma frcomp_assoc {X Y Z W} (T : frel Z W) (S : frel Y Z) (R : frel X Y) :
  fr_le (frcomp T (frcomp S R)) (frcomp (frcomp T S) R).
Proof.
  eexists. intros x w. apply f_exE. intros z.
  eapply n_exE; [apply f_fst|]. intros y.
  apply (n_exI (fun y => fand (R x y) (frcomp T S y w)) y). apply f_pair; [hyp|].
  apply (n_exI (fun z => fand (S y z) (T z w)) z). apply f_pair; [hyp|].
  apply n_wk. apply f_snd.
Qed.

Lemma frcomp_assoc_sym {X Y Z W} (T : frel Z W) (S : frel Y Z) (R : frel X Y) :
  fr_le (frcomp (frcomp T S) R) (frcomp T (frcomp S R)).
Proof.
  eexists. intros x w. apply f_exE. intros y.
  eapply n_exE; [apply f_snd|]. intros z.
  apply (n_exI (fun z => fand (frcomp S R x z) (T z w)) z). apply f_pair; [|hyp].
  apply (n_exI (fun y => fand (R x y) (S y z)) y). apply f_pair; [|hyp].
  apply n_wk. apply f_fst.
Qed.

(** ** La catégorie *)

Program Definition fr_setoid (X Y : pa F) : Setoid (frel X Y) := {| equiv := fr_eq |}.
Next Obligation.
  constructor.
  - intros R. split; apply fr_le_refl.
  - intros R S [H1 H2]. split; assumption.
  - intros R S T [H1 H2] [H3 H4]. split; eapply fr_le_trans; eassumption.
Qed.

Program Definition PAT : Category := {|
  obj := pa F;
  hom := frel;
  homset := fr_setoid;
  id := frid;
  compose := fun X Y Z S R => frcomp S R
|}.
Next Obligation.
  intros S S' [HS1 HS2] R R' [HR1 HR2]. split; apply frcomp_resp; assumption.
Qed.
Next Obligation. apply fr_le_eq, frcomp_id_l. Qed.
Next Obligation. apply fr_le_eq, frcomp_id_r. Qed.
Next Obligation. apply fr_le_eq, frcomp_assoc. Qed.
Next Obligation. apply fr_le_eq, frcomp_assoc_sym. Qed.

Lemma pat_prop_homs : prop_homs PAT.
Proof. intros X Y R S H. change (fr_eq R S). destruct H as [H]. exact H. Qed.

(** ** Le foncteur graphe PreAsm[E] → PreAsm[E,T] *)

Definition pgr {X Y : pa F} (f : pmap F X Y) : frel X Y.
Proof.
  refine (Build_frel X Y (fun x y => fand (E x) (rval F f x y)) _ _ _ _).
  - intros x x' y y' Hx Hy. apply fand_proper; [exact (pa_E_proper F X _ _ Hx)|].
    exact (PSet.peq_trans (rval_proper_l F f x x' y Hx) (rval_proper_r F f x' y y' Hy)).
  - destruct (rval_E F f (pm_track F _ _ f)) as [e H].
    eexists. intros x y. apply f_pair; [apply f_fst|apply H].
  - destruct (rval_uniq F f (pm_proper_l F f) (pm_func F _ _ f)) as [e H].
    eexists. intros x y y'. eapply f_comp; [|apply H].
    apply f_pair; [eapply f_comp; [apply f_fst|apply f_snd]|eapply f_comp; [apply f_snd|apply f_snd]].
  - destruct (rval_tot F f (pm_tot F _ _ f)) as [e H].
    eexists. intros x. eapply n_exE; [apply H|]. intros y.
    apply (n_exI (fun y => fand (E x) (rval F f x y)) y). apply f_pair; hyp.
Defined.

Lemma pgr_resp {X Y} (f g : pmap F X Y) : pm_eq F f g -> fr_le (pgr f) (pgr g).
Proof.
  intros [e H].
  destruct (rval_uniq F f (pm_proper_l F f) (pm_func F _ _ f)) as [eu U].
  destruct (rval_r F g) as [er Rr].
  eexists. intros x y. cbn [fr pgr]. apply f_pair; [apply f_fst|].
  eapply n_exE; [eapply f_comp; [apply f_fst|apply H]|]. intros y0.
  eapply f_comp; [|apply (Rr x y0 y)]. apply f_pair; [hyp|].
  eapply f_comp; [|apply (U x y0 y)]. apply f_pair; hyp.
Qed.

Lemma pgr_id (X : pa F) : fr_eq (pgr (pid F X)) (frid X).
Proof.
  apply fr_le_eq. destruct (@rval_id_elim F X) as [e H].
  eexists. intros x y. cbn [fr pgr frid]. apply f_pair; [apply f_fst|].
  eapply f_comp; [apply f_snd|apply H].
Qed.

Lemma pgr_comp {X Y Z} (g : pmap F Y Z) (f : pmap F X Y) :
  fr_eq (pgr (pcomp F g f)) (frcomp (pgr g) (pgr f)).
Proof.
  apply fr_le_eq.
  destruct (rval_decomp F f g) as [ed D]. destruct (rval_E F f (pm_track F _ _ f)) as [eE HE].
  eexists. intros x z. cbn [fr pgr frcomp].
  eapply n_exE; [eapply f_comp; [apply f_snd|apply D]|]. intros y.
  apply (n_exI (fun y => fand (fand (E x) (rval F f x y)) (fand (E y) (rval F g y z))) y).
  apply f_pair; [apply f_pair; hyp|]. apply f_pair; [|hyp].
  eapply f_comp; [|apply (HE x y)]. apply f_pair; hyp.
Qed.

Program Definition PGr : @Functor (PAP F) PAT := {|
  fobj := fun X => X;
  fmap := fun X Y f => pgr f
|}.
Next Obligation.
  intros f g H. change (pm_eq F f g) in H. apply fr_le_eq, pgr_resp, H.
Qed.
Next Obligation. apply pgr_id. Qed.
Next Obligation. apply pgr_comp. Qed.

(** **Fidélité** : des graphes égaux viennent de flèches ∼-égales. *)
Lemma PGr_faithful {X Y} (f g : pmap F X Y) : fr_le (pgr f) (pgr g) -> pm_eq F f g.
Proof.
  intros [e H]. destruct (rval_tot F f (pm_tot F _ _ f)) as [et T].
  eexists. intros x. eapply n_exE; [apply T|]. intros y.
  apply (n_exI (fun y => fand (rval F f x y) (rval F g x y)) y). apply f_pair; [hyp|].
  eapply f_comp; [|apply f_snd]. eapply f_comp; [|apply (H x y)]. apply f_pair; hyp.
Qed.

(** **Plénitude et choix unique.** PreAsm[E] vérifie le choix unique si
    toute relation fonctionnelle interne est (à égalité près) le graphe
    d'une flèche partielle du métalangage. C'est exactement la plénitude
    du foncteur graphe. *)
Definition unique_choice : Prop :=
  forall (X Y : pa F) (R : frel X Y), exists f : pmap F X Y, fr_eq (pgr f) R.

Lemma PGr_full_iff :
  unique_choice <-> (forall (X Y : pa F) (R : frel X Y), exists f : pmap F X Y, inhabited (fmap[PGr] f ≈ R)).
Proof.
  split.
  - intros H X Y R. destruct (H X Y R) as [f Hf]. exists f. constructor. exact Hf.
  - intros H X Y R. destruct (H X Y R) as [f Hf]. exists f. exact (pat_prop_homs _ _ _ _ Hf).
Qed.

End PAT.

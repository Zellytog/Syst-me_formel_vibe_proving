(** * PreAsmTot[E] et le foncteur vers Q[E]

    **PreAsmTot[E]** ([PATot]) : la version totale de PreAsm[E] des notes.
    - objets : ceux de [PA F] (setoïdes munis de E respectueux) ;
    - morphismes : les fonctions **totales** suivies (ceux de [PA F]) ;
    - égalité : l'**égalité de Kleene interne**, f ∼ g ssi E(x) ≤ f x =_L g x
      (pour des fonctions totales, c'est la forme de ∃y. fx ≃ y ∧ gx ≃ y).

    C'est donc [PA F] quotienté par ∼ : le foncteur [PATotJ] : [PA F] →
    [PATot] est l'identité sur les objets et sur les flèches. Le foncteur
    [TotP] : [PATot] → [PAP] (une fonction totale est une fonction partielle
    internement totale) est **fidèle** ([TotP_faithful]).

    **Le foncteur vers Q[E]** ([TotQ]) envoie (X, E) sur l'objet diagonal
    x ≈ y := E(x) ∧ x =_L y ([qdiagS], la version setoïde de [QE.qdiag] :
    =_L porte sur les prédicats respectueux) et une fonction sur elle-même.
    Il est **fidèle** ([TotQ_faithful]). Il n'est pas plein en général : une
    flèche de Q[E] entre objets diagonaux est une fonction quelconque des
    supports, pas forcément respectueuse pour ≡.

    Aucune hypothèse sur le cadre, aucun axiome. *)

From Category Require Import Lib Theory.Category Theory.Functor Instance.Sets.
From SF.Models Require Import PSet Frame FrameModel PreAsm CCCGen QE.
From SF.VE Require Import ND.
From SF.Topos Require Import PreAsmP.

Set Default Proof Using "All".

Section PATot.

Context (F : frame).

Local Notation Φ := (pcar (fprop F)).
Local Notation "φ —[ e ]→ ψ" := (fent (F := F) φ e ψ) (at level 70).
Local Notation L := (leib (F := F)).
Local Notation E x := (pa_E F _ x).

(** Les prédicats v ↦ a =_L f(v), pour f respectueuse. *)
Definition Lpm {X Y : pa F} (f : pa_mor F X Y) (a : Y) : pmor X (fprop F) :=
  Build_pmor X (fprop F) (fun v => L a (f v))
    (fun v v' H => leib_proper F a a (f v) (f v') (PSet.peq_refl a) (pfun_proper (pa_fun F X Y f) H)).

(** Une fonction respectueuse préserve =_L. *)
Lemma leib_map {X Y : pa F} (f : pa_mor F X Y) :
  exists e, forall x x' φ e1, φ —[e1]→ L x x' -> φ —[e_comp e1 e]→ L (f x) (f x').
Proof.
  eexists. intros x x' φ e1 H. eapply f_comp; [exact H|].
  change (L (f x) (f x')) with (Lpm f (f x) x'). apply (n_leib (Lpm f (f x)) x x'); [apply f_id|].
  apply n_refl.
Qed.

(** ** La catégorie *)

Definition tot_eq {X Y} (f g : pa_mor F X Y) : Prop := exists e, forall x, E x —[e]→ L (f x) (g x).

Lemma tot_eq_refl {X Y} (f : pa_mor F X Y) : tot_eq f f.
Proof. exists (e_refl F). intros x. apply n_refl. Qed.

Lemma tot_eq_sym {X Y} (f g : pa_mor F X Y) : tot_eq f g -> tot_eq g f.
Proof. intros [e H]. eexists. intros x. apply n_sym. apply H. Qed.

Lemma tot_eq_trans {X Y} (f g h : pa_mor F X Y) : tot_eq f g -> tot_eq g h -> tot_eq f h.
Proof. intros [e1 H1] [e2 H2]. eexists. intros x. apply (n_trans (f x) (g x) (h x)); [apply H1|apply H2]. Qed.

Lemma tot_comp_resp {X Y Z} (g g' : pa_mor F Y Z) (f f' : pa_mor F X Y) :
  tot_eq f f' -> tot_eq g g' -> tot_eq (pa_comp F g f) (pa_comp F g' f').
Proof.
  intros [e1 H1] [e2 H2]. destruct (leib_map g) as [em M]. destruct (pa_track F X Y f) as [et T].
  eexists. intros x. cbn.
  apply (n_trans (g (f x)) (g (f' x)) (g' (f' x))).
  - apply M, H1.
  - eapply f_comp; [|apply H2].
    change (E (f' x)) with (Epm F Y (f' x)). apply (n_leib (Epm F Y) (f x) (f' x)); [apply H1|apply T].
Qed.

Program Definition tot_setoid (X Y : pa F) : Setoid (pa_mor F X Y) := {| equiv := tot_eq |}.
Next Obligation.
  constructor.
  - intros f. apply tot_eq_refl.
  - intros f g. apply tot_eq_sym.
  - intros f g h. apply tot_eq_trans.
Qed.

Program Definition PATot : Category := {|
  obj := pa F;
  hom := pa_mor F;
  homset := tot_setoid;
  id := pa_id F;
  compose := fun X Y Z g f => pa_comp F g f
|}.
Next Obligation. intros g g' Hg f f' Hf. exact (tot_comp_resp g g' f f' Hf Hg). Qed.
Next Obligation. exists (e_refl F). intros a. apply n_refl. Qed.
Next Obligation. exists (e_refl F). intros a. apply n_refl. Qed.
Next Obligation. exists (e_refl F). intros a. apply n_refl. Qed.
Next Obligation. exists (e_refl F). intros a. apply n_refl. Qed.

Lemma patot_prop_homs : prop_homs PATot.
Proof. intros X Y f g H. change (tot_eq f g). destruct H as [H]. exact H. Qed.

(** ** PA F → PreAsmTot[E] : le quotient *)

Program Definition PATotJ : @Functor (PA F) PATot := {|
  fobj := fun X => X;
  fmap := fun X Y f => f
|}.
Next Obligation.
  intros f g H. exists (e_refl F). intros a.
  apply (n_eq _ _ _ _ (leib_proper F (f a) (f a) (f a) (g a) (PSet.peq_refl _) (H a))). apply n_refl.
Qed.
Next Obligation. exists (e_refl F). intros a. apply n_refl. Qed.
Next Obligation. exists (e_refl F). intros a. apply n_refl. Qed.

(** ** PreAsmTot[E] → PreAsm[E] : les fonctions totales parmi les partielles *)

Program Definition TotP : @Functor PATot (PAP F) := {|
  fobj := fun X => X;
  fmap := fun X Y f => pj F f
|}.
Next Obligation.
  intros f g [e H]. eexists. intros a.
  apply (n_exI (fun b => fand (rval F (pj F f) a b) (rval F (pj F g) a b)) (f a)). apply f_pair.
  - apply (rval_intro F (pj F f) a a (f a) (f a) (PSet.peq_refl _)); apply n_refl.
  - apply (rval_intro F (pj F g) a a (f a) (g a) (PSet.peq_refl _)); [apply n_refl|].
    apply n_sym, H.
Qed.
Next Obligation. apply pm_eq_incl. intros a b Hb. exact Hb. Qed.
Next Obligation. apply pm_eq_incl. intros a c Hc. exists (g a). split; [apply PSet.peq_refl|exact Hc]. Qed.

Lemma TotP_faithful {X Y} (f g : pa_mor F X Y) : pm_eq F (pj F f) (pj F g) -> tot_eq f g.
Proof.
  intros [e H].
  destruct (rval_uniq F (pj F f) (pm_proper_l F (pj F f)) (pm_func F _ _ (pj F f))) as [u1 U1].
  destruct (rval_uniq F (pj F g) (pm_proper_l F (pj F g)) (pm_func F _ _ (pj F g))) as [u2 U2].
  eexists. intros x. eapply n_exE; [apply H|]. intros y.
  apply (n_trans (f x) y (g x)).
  - eapply f_comp; [|apply (U1 x (f x) y)]. apply f_pair; [|eapply f_comp; [apply f_snd|apply f_fst]].
    apply (rval_intro F (pj F f) x x (f x) (f x) (PSet.peq_refl _)); apply n_refl.
  - apply n_sym. eapply f_comp; [|apply (U2 x (g x) y)]. apply f_pair; [|eapply f_comp; [apply f_snd|apply f_snd]].
    apply (rval_intro F (pj F g) x x (g x) (g x) (PSet.peq_refl _)); apply n_refl.
Qed.

(** ** PreAsmTot[E] → Q[E] *)

(** L'objet diagonal x ≈ y := E(x) ∧ x =_L y. Les évidences de symétrie et de
    transitivité sont extraites de preuves (types sigma). *)
Lemma qd_sym (X : pa F) : {e : fev F | forall x y : X, fand (E x) (L x y) —[e]→ fand (E y) (L y x)}.
Proof.
  eexists. intros x y. apply f_pair.
  - change (E y) with (Epm F X y). apply (n_leib (Epm F X) x y); [apply f_snd|apply f_fst].
  - apply n_sym. apply f_snd.
Defined.

Lemma qd_tr (X : pa F) :
  {e : fev F | forall x y z : X, fand (fand (E x) (L x y)) (fand (E y) (L y z)) —[e]→ fand (E x) (L x z)}.
Proof.
  eexists. intros x y z. apply f_pair.
  - eapply f_comp; [apply f_fst|apply f_fst].
  - apply (n_trans x y z); [eapply f_comp; [apply f_fst|apply f_snd]|eapply f_comp; [apply f_snd|apply f_snd]].
Defined.

Definition qdiagS (X : pa F) : qobj F :=
  Build_qobj F (pcar (pa_set F X)) (fun x y => fand (E x) (L x y))
    (proj1_sig (qd_sym X)) (proj2_sig (qd_sym X)) (proj1_sig (qd_tr X)) (proj2_sig (qd_tr X)).

Definition qmap {X Y : pa F} (f : pa_mor F X Y) : qmor F (qdiagS X) (qdiagS Y).
Proof.
  refine (Build_qmor F (qdiagS X) (qdiagS Y) (fun x => f x) _).
  destruct (pa_track F X Y f) as [et T]. destruct (leib_map f) as [em M].
  eexists. intros x x'. cbn. apply f_pair.
  - eapply f_comp; [apply f_fst|apply T].
  - apply M. apply f_snd.
Defined.

Program Definition TotQ : @Functor PATot (QE F) := {|
  fobj := fun X => qdiagS X;
  fmap := fun X Y f => qmap f
|}.
Next Obligation.
  intros f g [e H]. destruct (pa_track F _ _ f) as [et T].
  eexists. intros a. cbn. apply f_pair.
  - eapply f_comp; [apply f_fst|apply T].
  - eapply f_comp; [apply f_fst|apply H].
Qed.
Next Obligation. apply qmor_eq_ext. intros a. reflexivity. Qed.
Next Obligation. apply qmor_eq_ext. intros a. reflexivity. Qed.

(** **Fidélité.** *)
Lemma TotQ_faithful {X Y} (f g : pa_mor F X Y) : qmor_eq F (qmap f) (qmap g) -> tot_eq f g.
Proof.
  intros [e H]. eexists. intros x.
  eapply f_comp; [|apply f_snd]. eapply f_comp; [|apply (H x)].
  cbn. apply f_pair; [apply f_id|apply n_refl].
Qed.

End PATot.

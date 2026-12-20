(** * PreAsm[E] : morphismes partiels, totalité interne, égalité de Kleene

    La catégorie PreAsm[E] des notes (§6), pour un cadre d'évidence F
    quelconque, sans hypothèse :

    - **objets** : ceux de [Models/PreAsm.v], un setoïde X (le cas discret
      est celui des notes) muni de E : X → Φ respectueux ;
    - **morphismes** : des fonctions partielles, représentées par leur
      **graphe** R ⊆ X × Y (respectueux, fonctionnel à ≡ près), avec
      - le **suivi sur le domaine** : E(x) —e→ E'(y) dès que R x y ;
      - la **totalité interne** (Tot) : E(x) ≤ [x ∈ dom R], où
        [x ∈ D] := ⋁_{d ∈ D} x =_L d est l'appartenance de Leibniz ;
    - **égalité** : l'égalité de Kleene interne,
      f ∼ g  ssi  E(x) ≤ ∃y. f(x) ≃ y ∧ g(x) ≃ y,
      où « f(x) ≃ y » ([rval]) est ⋁_{(d,w) ∈ R} x =_L d ∧ w =_L y.

    L'égalité de Leibniz =_L est relative aux prédicats respectueux
    ([FrameModel.leib]). Composition, identités, lois de catégorie : aucune
    hypothèse sur le cadre (pas même la vacuité de ⊥) ; toutes les
    manipulations hors du domaine passent par des transports de Leibniz.

    **Le foncteur de comparaison** [PAJ] : [PA F] → [PAP F] est l'identité
    sur les objets et envoie une fonction totale suivie sur son graphe ; il
    passe au quotient (deux fonctions égales point par point sont ∼), et ce
    quotient est exactement ce qui rend l'exponentielle de PreAsm[E] faible.

    **Structure** (toujours sans hypothèse sur le cadre) :
    - objet terminal et produits ([PAP_Terminal], [PAP_Cartesian]) ;
    - **égalisateurs** par restriction : (X, E(x) ∧ ∃y. f(x) ≃ y ∧ g(x) ≃ y)
      ([pequ]), avec factorisation ([pequ_lift]) et unicité ([pequ_mono]) ;
    - **exponentielle faible** ([paexpw]) : les fonctions *partielles*
      Y ⇀ Z (graphes respectueux et fonctionnels), avec
      E(φ) := ∀y. E(y) ⊃ ⋁_{z ∣ φ(y,z)} E(z) ; évaluation ([peval]),
      curryfication ([pcurryw]) et β ([pcurryw_beta]), sans unicité ;
    - **le tripos** ([pap_tripos]) : prédicats respectueux, ordre relatif
      à l'existence, réindexation f*(q)(x) := ∃y. f(x) ≃ y ∧ q(y), ∀/∃ et
      égalité de Leibniz comme dans [PA F], prédicat générique (Φ, ⊤).
      Les adjonctions, l'égalité et le prédicat générique se transfèrent
      de [PA F] le long de [PAJ] ([pj_reidx]) ; Beck–Chevalley, le long
      d'une flèche partielle quelconque, se prouve directement.

    Une remarque d'outillage : la seule façon de transporter le long de
    x =_L d une proposition qui parle du **graphe** en x (« il existe w avec
    R x w et … ») est de l'indexer par {w ∣ R x w}, ensemble qui dépend de
    x ; les ⋁ sur deux ensembles d'indices dont les images coïncident sont
    égaux ([fex_img]), ce qui rend ces prédicats respectueux. *)

From Category Require Import Lib Theory.Category Theory.Functor Instance.Sets
  Structure.Terminal Structure.Cartesian.
From SF.Models Require Import PSet Frame FrameModel Hyperdoctrine Tripos PreAsm CCCGen.
From SF.VE Require Import ND.

Set Default Proof Using "All".

Section PAP.

Context (F : frame).

Local Notation Φ := (pcar (fprop F)).
Local Notation "φ —[ e ]→ ψ" := (fent (F := F) φ e ψ) (at level 70).
Local Notation L := (leib (F := F)).
Local Notation E x := (pa_E F _ x).

(** ** ⋀ et ⋁ ne dépendent que de l'image de la famille *)

Lemma fall_img {I J : Type} (f : I -> Φ) (g : J -> Φ) :
  (forall i, exists j, f i ≡ g j) -> (forall j, exists i, g j ≡ f i) -> fall f ≡ fall g.
Proof.
  intros H1 H2. apply fallP_proper. intros ψ. split.
  - intros [i Hi]. destruct (H1 i) as [j Hj]. exists j. exact (PSet.peq_trans Hi Hj).
  - intros [j Hj]. destruct (H2 j) as [i Hi]. exists i. exact (PSet.peq_trans Hj Hi).
Qed.

Lemma fex_img {I J : Type} (f : I -> Φ) (g : J -> Φ) :
  (forall i, exists j, f i ≡ g j) -> (forall j, exists i, g j ≡ f i) -> fex f ≡ fex g.
Proof.
  intros H1 H2. apply fall_proper. intros χ. apply fimp_proper; [|apply PSet.peq_refl].
  apply fall_img.
  - intros i. destruct (H1 i) as [j Hj]. exists j. apply fimp_proper; [exact Hj|apply PSet.peq_refl].
  - intros j. destruct (H2 j) as [i Hi]. exists i. apply fimp_proper; [exact Hi|apply PSet.peq_refl].
Qed.

Lemma fex_sig_iff {A : Type} (P Q : A -> Prop) (h : A -> Φ) :
  (forall a, P a <-> Q a) ->
  fex (fun s : {a | P a} => h (proj1_sig s)) ≡ fex (fun s : {a | Q a} => h (proj1_sig s)).
Proof.
  intros H. apply fex_img.
  - intros [a p]. exists (exist _ a (proj1 (H a) p)). apply PSet.peq_refl.
  - intros [a q]. exists (exist _ a (proj2 (H a) q)). apply PSet.peq_refl.
Qed.

(** ** Accès aux hypothèses d'un contexte *)

Ltac hyp :=
  lazymatch goal with
  | |- fent (fand _ _) _ _ =>
      first [ apply f_snd
            | eapply n_snd; apply f_snd
            | eapply n_fst; apply f_snd
            | apply n_wk; hyp ]
  | |- _ => apply f_id
  end.

(** ** Graphes et valeurs *)

Definition Epm (X : pa F) : pmor X (fprop F) :=
  Build_pmor X (fprop F) (fun x => E x) (fun x x' H => pa_E_proper F X x x' H).

Definition lmem {X : pset} (D : X -> Prop) (x : X) : Φ :=
  fex (fun d : {d | D d} => L x (proj1_sig d)).

Definition pdom {X Y : Type} (R : X -> Y -> Prop) (x : X) : Prop := exists y, R x y.

(** « f(x) ≃ y » : il y a un point (d, w) du graphe avec x =_L d et w =_L y. *)
Definition rval {X Y : pa F} (R : X -> Y -> Prop) (x : X) (y : Y) : Φ :=
  fex (fun p : {p : X * Y | R (fst p) (snd p)} =>
         fand (L x (fst (proj1_sig p))) (L (snd (proj1_sig p)) y)).

Definition rcomp {X Y Z : Type} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) (x : X) (z : Z) : Prop :=
  exists y, R x y /\ S y z.

Lemma rval_intro {X Y : pa F} (R : X -> Y -> Prop) x d y w (H : R d w) φ e1 e2 :
  φ —[e1]→ L x d -> φ —[e2]→ L w y -> φ —[e_comp (e_pair e1 e2) e_exI]→ rval R x y.
Proof.
  intros H1 H2. eapply f_comp; [apply f_pair; [exact H1|exact H2]|].
  exact (f_exI _ (fun p : {p : X * Y | R (fst p) (snd p)} =>
                    fand (L x (fst (proj1_sig p))) (L (snd (proj1_sig p)) y))
               (exist (fun p : X * Y => R (fst p) (snd p)) (d, w) H)).
Qed.

Lemma rval_elim {X Y : pa F} (R : X -> Y -> Prop) φ x y χ e0 e :
  φ —[e0]→ rval R x y ->
  (forall d w, R d w -> fand φ (fand (L x d) (L w y)) —[e]→ χ) ->
  φ —[e_exE_ctx e0 e]→ χ.
Proof.
  intros H0 H. apply (n_exE _ φ χ e0 e H0). intros [[d w] Hdw]. exact (H d w Hdw).
Qed.

(** Une valeur donne l'appartenance au domaine. *)
Lemma rval_lmem {X Y : pa F} (R : X -> Y -> Prop) :
  exists e, forall x y, rval R x y —[e]→ lmem (pdom R) x.
Proof.
  eexists. intros x y. eapply rval_elim; [apply f_id|]. intros d w H.
  apply (n_exI (fun s : {d | pdom R d} => L x (proj1_sig s)) (exist _ d (ex_intro _ w H))). hyp.
Qed.

(** La totalité interne donne une valeur. *)
Lemma rval_tot {X Y : pa F} (R : X -> Y -> Prop) (Htot : exists e, forall x : X, E x —[e]→ lmem (pdom R) x) :
  exists e, forall x, E x —[e]→ fex (fun y => rval R x y).
Proof.
  destruct Htot as [et Ht]. eexists. intros x.
  eapply n_exE; [apply Ht|]. intros [d [w H]]. cbn.
  apply (n_exI (fun y => rval R x y) w). apply (rval_intro R x d w w H); [hyp|apply n_refl].
Qed.

(** Le long d'une valeur, l'existence se transporte. *)
Lemma rval_E {X Y : pa F} (R : X -> Y -> Prop) (Htr : exists e, forall x y, R x y -> E x —[e]→ E y) :
  exists e, forall x y, fand (E x) (rval R x y) —[e]→ E y.
Proof.
  destruct Htr as [et Ht]. eexists. intros x y.
  eapply rval_elim; [apply f_snd|]. intros d w H.
  change (E y) with (Epm Y y). apply (n_leib (Epm Y) w y); [hyp|].
  eapply f_comp; [|apply (Ht d w H)].
  change (E d) with (Epm X d). apply (n_leib (Epm X) x d); [hyp|].
  apply n_wk. apply f_fst.
Qed.

(** Transport le long d'un argument : x =_L x' et f(x') ≃ y donnent f(x) ≃ y. *)
Lemma rval_r {X Y : pa F} (R : X -> Y -> Prop) :
  exists e, forall x y y', fand (rval R x y) (L y y') —[e]→ rval R x y'.
Proof.
  eexists. intros x y y'. eapply rval_elim; [apply f_fst|]. intros d w H.
  apply (rval_intro R x d y' w H); [hyp|]. apply (n_trans w y y'); hyp.
Qed.

Lemma rval_l {X Y : pa F} (R : X -> Y -> Prop) :
  exists e, forall x x' y, fand (L x x') (rval R x' y) —[e]→ rval R x y.
Proof.
  eexists. intros x x' y. eapply rval_elim; [apply f_snd|]. intros d w H.
  apply (rval_intro R x d y w H); [|hyp]. apply (n_trans x x' d); hyp.
Qed.

(** Inclusion de graphes. *)
Lemma rval_incl {X Y : pa F} (R S : X -> Y -> Prop) (H : forall x y, R x y -> S x y) :
  exists e, forall x y, rval R x y —[e]→ rval S x y.
Proof.
  eexists. intros x y. eapply rval_elim; [apply f_id|]. intros d w Hdw.
  apply (rval_intro S x d y w (H d w Hdw)); hyp.
Qed.

(** Le prédicat c ↦ ⋁_{w ∣ R c w} a =_L w est respectueux. *)
Definition Ppm {X Y : pa F} (R : X -> Y -> Prop) (HR : forall c c' w, c ≡ c' -> R c w -> R c' w) (a : Y) : pmor X (fprop F) :=
  Build_pmor X (fprop F) (fun c => fex (fun s : {w | R c w} => L a (proj1_sig s)))
    (fun c c' Hc => fex_sig_iff _ _ (fun w => L a w)
                      (fun w => conj (HR c c' w Hc) (HR c' c w (PSet.peq_sym Hc)))).

(** Le prédicat v ↦ ⋁_{c ∣ R c v} a =_L c est respectueux. *)
Definition Qpm {X Y : pa F} (R : X -> Y -> Prop) (HR : forall c v v', v ≡ v' -> R c v -> R c v') (a : X) : pmor Y (fprop F) :=
  Build_pmor Y (fprop F) (fun v => fex (fun s : {c | R c v} => L a (proj1_sig s)))
    (fun v v' Hv => fex_sig_iff _ _ (fun c => L a c)
                      (fun c => conj (HR c v v' Hv) (HR c v' v (PSet.peq_sym Hv)))).

(** **Unicité interne** : f(x) ≃ y et f(x) ≃ y' donnent y =_L y'. *)
Lemma rval_uniq {X Y : pa F} (R : X -> Y -> Prop)
  (HR : forall c c' w, c ≡ c' -> R c w -> R c' w)
  (Hf : forall c w w', R c w -> R c w' -> w ≡ w') :
  exists e, forall x y y', fand (rval R x y) (rval R x y') —[e]→ L y y'.
Proof.
  eexists. intros x y y'.
  eapply rval_elim; [apply f_fst|]. intros d1 w1 H1.
  eapply rval_elim; [apply n_wk; apply f_snd|]. intros d2 w2 H2.
  (* d1 =_L d2, puis transport de ⋁_{w ∣ R · w} w1 =_L w *)
  eapply n_exE.
  - change (fex (fun s : {w | R d2 w} => L w1 (proj1_sig s))) with (Ppm R HR w1 d2).
    apply (n_leib (Ppm R HR w1) d1 d2).
    + apply (n_trans d1 x d2); [apply n_sym; hyp|hyp].
    + apply (n_exI (fun s : {w | R d1 w} => L w1 (proj1_sig s)) (exist _ w1 H1)). apply n_refl.
  - intros [w Hw]. cbn [proj1_sig].
    assert (Ew : L w1 w ≡ L w1 w2) by exact (leib_proper F _ _ _ _ (PSet.peq_refl w1) (Hf d2 w w2 Hw H2)).
    apply (n_trans y w2 y').
    + apply (n_trans y w1 w2); [apply n_sym; hyp|]. apply (n_eq _ _ _ _ Ew). hyp.
    + hyp.
Qed.

(** **Composition des valeurs** : f(x) ≃ y et g(y) ≃ z donnent (g∘f)(x) ≃ z. *)
Lemma rval_comp {X Y Z : pa F} (R : X -> Y -> Prop) (S : Y -> Z -> Prop)
  (HR : forall c v v', v ≡ v' -> R c v -> R c v') :
  exists e, forall x y z, fand (rval R x y) (rval S y z) —[e]→ rval (rcomp R S) x z.
Proof.
  eexists. intros x y z.
  eapply rval_elim; [apply f_fst|]. intros d w Hdw.
  eapply rval_elim; [apply n_wk; apply f_snd|]. intros d' u Hdu.
  (* w =_L d' ; on transporte ⋁_{c ∣ R c ·} d =_L c de w à d' *)
  eapply n_exE.
  - change (fex (fun s : {c | R c d'} => L d (proj1_sig s))) with (Qpm R HR d d').
    apply (n_leib (Qpm R HR d) w d').
    + apply (n_trans w y d'); hyp.
    + apply (n_exI (fun s : {c | R c w} => L d (proj1_sig s)) (exist _ d Hdw)). apply n_refl.
  - intros [c Hc]. cbn [proj1_sig].
    apply (rval_intro (rcomp R S) x c z u (ex_intro _ d' (conj Hc Hdu))).
    + apply (n_trans x d c); hyp.
    + hyp.
Qed.



(** ** Les morphismes *)

Record pmap (X Y : pa F) := {
  pm_rel :> X -> Y -> Prop;
  pm_proper : forall x x' y y', x ≡ x' -> y ≡ y' -> pm_rel x y -> pm_rel x' y';
  pm_func : forall x y y', pm_rel x y -> pm_rel x y' -> y ≡ y';
  pm_track : exists e, forall x y, pm_rel x y -> E x —[e]→ E y;
  pm_tot : exists e, forall x : X, E x —[e]→ lmem (pdom pm_rel) x
}.

Arguments pm_rel {X Y} _ _ _.
Arguments pm_proper {X Y} _ {x x' y y'} _ _ _.
Arguments pm_func {X Y} _ {x y y'} _ _.
Arguments pm_track {X Y} _.
Arguments pm_tot {X Y} _.

Lemma pm_proper_l {X Y} (f : pmap X Y) c c' w : c ≡ c' -> f c w -> f c' w.
Proof. intros H. apply (pm_proper f H (PSet.peq_refl w)). Qed.

Lemma pm_proper_r {X Y} (f : pmap X Y) c v v' : v ≡ v' -> f c v -> f c v'.
Proof. intros H. apply (pm_proper f (PSet.peq_refl c) H). Qed.

(** **L'égalité de Kleene interne.** *)
Definition pm_eq {X Y} (f g : pmap X Y) : Prop :=
  exists e, forall x : X, E x —[e]→ fex (fun y : Y => fand (rval f x y) (rval g x y)).

(** Deux graphes inclus l'un dans l'autre sont égaux. *)
Lemma pm_eq_incl {X Y} (f g : pmap X Y) : (forall x y, f x y -> g x y) -> pm_eq f g.
Proof.
  intros H. destruct (rval_tot f (pm_tot f)) as [e1 H1]. destruct (rval_incl f g H) as [e2 H2].
  eexists. intros x. eapply n_exE; [apply H1|]. intros y.
  apply (n_exI (fun y => fand (rval f x y) (rval g x y)) y). apply f_pair; [hyp|].
  eapply f_comp; [|apply H2]. hyp.
Qed.

Lemma pm_eq_refl {X Y} (f : pmap X Y) : pm_eq f f.
Proof. apply pm_eq_incl. auto. Qed.

Lemma pm_eq_sym {X Y} (f g : pmap X Y) : pm_eq f g -> pm_eq g f.
Proof.
  intros [e H]. eexists. intros x. eapply n_exE; [apply H|]. intros y.
  apply (n_exI (fun y => fand (rval g x y) (rval f x y)) y). apply f_pair; hyp.
Qed.

Lemma pm_eq_trans {X Y} (f g h : pmap X Y) : pm_eq f g -> pm_eq g h -> pm_eq f h.
Proof.
  intros [e1 H1] [e2 H2].
  destruct (rval_uniq g (pm_proper_l g) (@pm_func _ _ g)) as [eu Hu].
  destruct (rval_r f) as [er Hr].
  eexists. intros x.
  eapply n_exE; [apply H1|]. intros y1.
  eapply n_exE; [apply n_wk; apply H2|]. intros y2.
  apply (n_exI (fun y => fand (rval f x y) (rval h x y)) y2). apply f_pair; [|hyp].
  eapply f_comp; [|apply (Hr x y1 y2)]. apply f_pair; [hyp|].
  eapply f_comp; [|apply (Hu x y1 y2)]. apply f_pair; hyp.
Qed.

(** ** Identités et composition *)

Definition pid (X : pa F) : pmap X X.
Proof.
  refine (Build_pmap X X (fun x y => y ≡ x) _ _ _ _).
  - intros x x' y y' Hx Hy H. exact (PSet.peq_trans (PSet.peq_sym Hy) (PSet.peq_trans H Hx)).
  - intros x y y' H1 H2. exact (PSet.peq_trans H1 (PSet.peq_sym H2)).
  - exists e_id. intros x y H. apply (fent_eq_r _ _ _ _ (pa_E_proper F X _ _ (PSet.peq_sym H))). apply f_id.
  - exists (e_comp (e_refl F) e_exI). intros x.
    apply (n_exI (fun d : {d | pdom (fun x0 y0 : X => y0 ≡ x0) d} => L x (proj1_sig d))
                 (exist _ x (ex_intro (fun y : X => y ≡ x) x (PSet.peq_refl x)))).
    apply n_refl.
Defined.

Definition pcomp {X Y Z} (g : pmap Y Z) (f : pmap X Y) : pmap X Z.
Proof.
  refine (Build_pmap X Z (rcomp f g) _ _ _ _).
  - intros x x' z z' Hx Hz [y [H1 H2]]. exists y.
    split; [exact (pm_proper_l f _ _ _ Hx H1)|exact (pm_proper_r g _ _ _ Hz H2)].
  - intros x z z' [y [H1 H2]] [y' [H1' H2']].
    exact (pm_func g H2 (pm_proper_l g _ _ _ (PSet.peq_sym (pm_func f H1 H1')) H2')).
  - destruct (pm_track f) as [ef Hf], (pm_track g) as [eg Hg].
    exists (e_comp ef eg). intros x z [y [H1 H2]]. eapply f_comp; [apply Hf, H1|apply Hg, H2].
  - (* (Tot) se compose : f(x) ≃ y, E(y), g(y) ≃ z, d'où (g∘f)(x) ≃ z *)
    destruct (rval_tot f (pm_tot f)) as [e1 H1].
    destruct (rval_E f (pm_track f)) as [e2 H2].
    destruct (rval_tot g (pm_tot g)) as [e3 H3].
    destruct (rval_comp f g (pm_proper_r f)) as [e4 H4].
    destruct (rval_lmem (rcomp f g)) as [e5 H5].
    eexists. intros x.
    eapply n_exE; [apply H1|]. intros y.
    eapply n_cut; [apply H2|].
    eapply n_exE; [eapply f_comp; [apply f_snd|apply H3]|]. intros z.
    eapply f_comp; [|apply (H5 x z)].
    eapply f_comp; [|apply (H4 x y z)]. apply f_pair; hyp.
Defined.

Lemma pcomp_resp {X Y Z} (g g' : pmap Y Z) (f f' : pmap X Y) :
  pm_eq f f' -> pm_eq g g' -> pm_eq (pcomp g f) (pcomp g' f').
Proof.
  intros [e1 H1] [e2 H2].
  destruct (rval_E f (pm_track f)) as [eE HE].
  destruct (rval_comp f g (pm_proper_r f)) as [c1 C1].
  destruct (rval_comp f' g' (pm_proper_r f')) as [c2 C2].
  eexists. intros x.
  eapply n_exE; [apply H1|]. intros y.
  eapply n_cut; [eapply f_comp; [|apply (HE x y)]; apply f_pair; hyp|].
  eapply n_exE; [eapply f_comp; [apply f_snd|apply H2]|]. intros z.
  apply (n_exI (fun z => fand (rval (pcomp g f) x z) (rval (pcomp g' f') x z)) z). apply f_pair.
  - eapply f_comp; [|apply (C1 x y z)]. apply f_pair; hyp.
  - eapply f_comp; [|apply (C2 x y z)]. apply f_pair; hyp.
Qed.

Lemma pcomp_id_l {X Y} (f : pmap X Y) : pm_eq (pcomp (pid Y) f) f.
Proof. apply pm_eq_incl. intros x y [y0 [H1 H2]]. exact (pm_proper_r f _ _ _ (PSet.peq_sym H2) H1). Qed.

Lemma pcomp_id_r {X Y} (f : pmap X Y) : pm_eq (pcomp f (pid X)) f.
Proof. apply pm_eq_incl. intros x y [x0 [H1 H2]]. exact (pm_proper_l f _ _ _ H1 H2). Qed.

Lemma pcomp_assoc {X Y Z W} (h : pmap Z W) (g : pmap Y Z) (f : pmap X Y) :
  pm_eq (pcomp h (pcomp g f)) (pcomp (pcomp h g) f).
Proof.
  apply pm_eq_incl. intros x w [z [[y [H1 H2]] H3]]. exists y. split; [exact H1|]. exists z. auto.
Qed.

Lemma pcomp_assoc_sym {X Y Z W} (h : pmap Z W) (g : pmap Y Z) (f : pmap X Y) :
  pm_eq (pcomp (pcomp h g) f) (pcomp h (pcomp g f)).
Proof.
  apply pm_eq_incl. intros x w [y [H1 [z [H2 H3]]]]. exists z. split; [|exact H3]. exists y. auto.
Qed.

(** ** La catégorie PreAsm[E] *)

Program Definition pm_setoid (X Y : pa F) : Setoid (pmap X Y) := {| equiv := pm_eq |}.
Next Obligation.
  constructor.
  - intros f. apply pm_eq_refl.
  - intros f g. apply pm_eq_sym.
  - intros f g h. apply pm_eq_trans.
Qed.

Program Definition PAP : Category := {|
  obj := pa F;
  hom := pmap;
  homset := pm_setoid;
  id := pid;
  compose := fun X Y Z g f => pcomp g f
|}.
Next Obligation. intros g g' Hg f f' Hf. exact (pcomp_resp g g' f f' Hf Hg). Qed.
Next Obligation. apply pcomp_id_l. Qed.
Next Obligation. apply pcomp_id_r. Qed.
Next Obligation. apply pcomp_assoc. Qed.
Next Obligation. apply pcomp_assoc_sym. Qed.

Lemma pap_prop_homs : prop_homs PAP.
Proof. intros X Y f g H. change (pm_eq f g). destruct H as [H]. exact H. Qed.

(** ** Le foncteur de comparaison [PA F] → [PAP] *)

Definition pj {X Y : pa F} (f : pa_mor F X Y) : pmap X Y.
Proof.
  refine (Build_pmap X Y (fun x y => y ≡ f x) _ _ _ _).
  - intros x x' y y' Hx Hy H.
    exact (PSet.peq_trans (PSet.peq_sym Hy) (PSet.peq_trans H (pfun_proper (pa_fun F X Y f) Hx))).
  - intros x y y' H1 H2. exact (PSet.peq_trans H1 (PSet.peq_sym H2)).
  - destruct (pa_track F X Y f) as [e He]. exists e. intros x y H.
    apply (fent_eq_r _ _ _ _ (pa_E_proper F Y _ _ (PSet.peq_sym H))). apply He.
  - exists (e_comp (e_refl F) e_exI). intros x.
    apply (n_exI (fun d : {d | pdom (fun (x0 : X) (y0 : Y) => y0 ≡ f x0) d} => L x (proj1_sig d))
                 (exist _ x (ex_intro (fun y : Y => y ≡ f x) (f x) (PSet.peq_refl _)))).
    apply n_refl.
Defined.

Program Definition PAJ : @Functor (PA F) PAP := {|
  fobj := fun X => X;
  fmap := fun X Y f => pj f
|}.
Next Obligation.
  intros f g H. apply pm_eq_incl. intros a b Hb. exact (PSet.peq_trans Hb (H a)).
Qed.
Next Obligation. apply pm_eq_incl. intros a b Hb. exact Hb. Qed.
Next Obligation.
  apply pm_eq_incl. intros a c Hc. exists (g a). split; [apply PSet.peq_refl|exact Hc].
Qed.

(** ** Objet terminal *)

Definition pone (X : pa F) : pmap X (paunit F) := pj (pa_one F X).

Lemma pone_unique {X} (f g : pmap X (paunit F)) : pm_eq f g.
Proof.
  apply (pm_eq_trans _ (pone X)).
  - apply pm_eq_incl. intros a b c. exact Logic.I.
  - apply pm_eq_sym. apply pm_eq_incl. intros a b c. exact Logic.I.
Qed.

Definition PAP_Terminal : @Terminal PAP :=
  @Build_Terminal PAP (paunit F) pone (fun X f g => pone_unique f g).

(** ** Produits *)

(** Leibniz sur un produit, composante par composante. *)
Lemma leib_pair {Y Z : pa F} :
  exists e, forall (a a' : Y) (b b' : Z), fand (L a a') (L b b') —[e]→
    L ((a, b) : paprod F Y Z) ((a', b') : paprod F Y Z).
Proof.
  eexists. intros a a' b b'.
  pose (P1 := Build_pmor Y (fprop F) (fun v => L ((a, b) : paprod F Y Z) ((v, b) : paprod F Y Z))
                (fun v v' Hv => leib_proper F ((a, b) : paprod F Y Z) ((a, b) : paprod F Y Z)
                   ((v, b) : paprod F Y Z) ((v', b) : paprod F Y Z) (PSet.peq_refl _) (conj Hv (PSet.peq_refl b)))).
  pose (P2 := Build_pmor Z (fprop F) (fun v => L ((a, b) : paprod F Y Z) ((a', v) : paprod F Y Z))
                (fun v v' Hv => leib_proper F ((a, b) : paprod F Y Z) ((a, b) : paprod F Y Z)
                   ((a', v) : paprod F Y Z) ((a', v') : paprod F Y Z) (PSet.peq_refl _) (conj (PSet.peq_refl a') Hv))).
  change (L ((a, b) : paprod F Y Z) ((a', b') : paprod F Y Z)) with (P2 b').
  apply (n_leib P2 b b'); [hyp|].
  change (P2 b) with (P1 a'). apply (n_leib P1 a a'); [hyp|]. apply n_refl.
Qed.

Definition rfork {X Y Z : pa F} (R : X -> Y -> Prop) (S : X -> Z -> Prop) (x : X) (p : paprod F Y Z) : Prop :=
  R x (fst p) /\ S x (snd p).

(** f(x) ≃ a et g(x) ≃ b donnent ⟨f, g⟩(x) ≃ (a, b) : les deux points du
    graphe sont ramenés au même argument par un transport de Leibniz. *)
Lemma rval_fork {X Y Z : pa F} (R : X -> Y -> Prop) (S : X -> Z -> Prop)
  (HS : forall c c' w, c ≡ c' -> S c w -> S c' w) :
  exists e, forall x a b, fand (rval R x a) (rval S x b) —[e]→ rval (rfork R S) x ((a, b) : paprod F Y Z).
Proof.
  destruct (@leib_pair Y Z) as [ep Hp].
  eexists. intros x a b.
  eapply rval_elim; [apply f_fst|]. intros d w Hdw.
  eapply rval_elim; [apply n_wk; apply f_snd|]. intros d' u Hdu.
  eapply n_exE.
  - change (fex (fun s : {w' | S d w'} => L u (proj1_sig s))) with (Ppm S HS u d).
    apply (n_leib (Ppm S HS u) d' d).
    + apply (n_trans d' x d); [apply n_sym; hyp|hyp].
    + apply (n_exI (fun s : {w' | S d' w'} => L u (proj1_sig s)) (exist _ u Hdu)). apply n_refl.
  - intros [w' Hw']. cbn [proj1_sig].
    apply (rval_intro (rfork R S) x d _ ((w, w') : paprod F Y Z) (conj Hdw Hw')); [hyp|].
    eapply f_comp; [|apply (Hp w a w' b)]. apply f_pair; [hyp|].
    apply (n_trans w' u b); [apply n_sym; hyp|hyp].
Qed.

Lemma rval_proper_r {X Y : pa F} (R : X -> Y -> Prop) x y y' : y ≡ y' -> rval R x y ≡ rval R x y'.
Proof.
  intros H. apply fex_proper. intros p. apply fand_proper; [apply PSet.peq_refl|].
  apply leib_proper; [apply PSet.peq_refl|exact H].
Qed.

Definition pfork {X Y Z} (f : pmap X Y) (g : pmap X Z) : pmap X (paprod F Y Z).
Proof.
  refine (Build_pmap X (paprod F Y Z) (rfork f g) _ _ _ _).
  - intros x x' p p' Hx [H1 H2] [Hf Hg]. split; [exact (pm_proper f Hx H1 Hf)|exact (pm_proper g Hx H2 Hg)].
  - intros x p p' [Hf Hg] [Hf' Hg']. split; [exact (pm_func f Hf Hf')|exact (pm_func g Hg Hg')].
  - destruct (pm_track f) as [ef Hf], (pm_track g) as [eg Hg].
    exists (e_pair ef eg). intros x p [H1 H2]. apply f_pair; [apply Hf, H1|apply Hg, H2].
  - destruct (rval_tot f (pm_tot f)) as [e1 H1].
    destruct (rval_tot g (pm_tot g)) as [e2 H2].
    destruct (rval_fork f g (pm_proper_l g)) as [e3 H3].
    destruct (rval_lmem (rfork f g)) as [e4 H4].
    eexists. intros x.
    eapply n_exE; [apply H1|]. intros a.
    eapply n_exE; [apply n_wk; apply H2|]. intros b.
    eapply f_comp; [|apply (H4 x ((a, b) : paprod F Y Z))].
    eapply f_comp; [|apply (H3 x a b)]. apply f_pair; hyp.
Defined.

Definition pexl (Y Z : pa F) : pmap (paprod F Y Z) Y := pj (pa_exl F Y Z).
Definition pexr (Y Z : pa F) : pmap (paprod F Y Z) Z := pj (pa_exr F Y Z).

Lemma pfork_resp {X Y Z} (f f' : pmap X Y) (g g' : pmap X Z) :
  pm_eq f f' -> pm_eq g g' -> pm_eq (pfork f g) (pfork f' g').
Proof.
  intros [e1 H1] [e2 H2].
  destruct (rval_fork f g (pm_proper_l g)) as [c1 C1].
  destruct (rval_fork f' g' (pm_proper_l g')) as [c2 C2].
  eexists. intros x.
  eapply n_exE; [apply H1|]. intros a.
  eapply n_exE; [apply n_wk; apply H2|]. intros b.
  apply (n_exI (fun p => fand (rval (pfork f g) x p) (rval (pfork f' g') x p)) ((a, b) : paprod F Y Z)).
  apply f_pair.
  - eapply f_comp; [|apply (C1 x a b)]. apply f_pair; hyp.
  - eapply f_comp; [|apply (C2 x a b)]. apply f_pair; hyp.
Qed.

Lemma pexl_fork {X Y Z} (f : pmap X Y) (g : pmap X Z) : pm_eq (pcomp (pexl Y Z) (pfork f g)) f.
Proof. apply pm_eq_incl. intros x a [p [[Hf Hg] Ha]]. exact (pm_proper_r f _ _ _ (PSet.peq_sym Ha) Hf). Qed.

Lemma pexr_fork {X Y Z} (f : pmap X Y) (g : pmap X Z) : pm_eq (pcomp (pexr Y Z) (pfork f g)) g.
Proof. apply pm_eq_incl. intros x b [p [[Hf Hg] Hb]]. exact (pm_proper_r g _ _ _ (PSet.peq_sym Hb) Hg). Qed.

(** Unicité : h est déterminé (à ∼ près) par exl ∘ h et exr ∘ h. *)
Lemma pfork_unique {X Y Z} (f : pmap X Y) (g : pmap X Z) (h : pmap X (paprod F Y Z)) :
  pm_eq (pcomp (pexl Y Z) h) f -> pm_eq (pcomp (pexr Y Z) h) g -> pm_eq h (pfork f g).
Proof.
  intros [e1 H1] [e2 H2].
  destruct (rval_tot h (pm_tot h)) as [et Ht].
  destruct (rval_comp h (pexl Y Z) (pm_proper_r h)) as [c1 C1].
  destruct (rval_comp h (pexr Y Z) (pm_proper_r h)) as [c2 C2].
  destruct (rval_uniq (pcomp (pexl Y Z) h) (pm_proper_l _) (@pm_func _ _ _)) as [u1 U1].
  destruct (rval_uniq (pcomp (pexr Y Z) h) (pm_proper_l _) (@pm_func _ _ _)) as [u2 U2].
  destruct (rval_r f) as [r1 R1]. destruct (rval_r g) as [r2 R2].
  destruct (rval_fork f g (pm_proper_l g)) as [k K].
  eexists. intros x.
  eapply n_exE; [apply Ht|]. intros p.
  eapply n_exE; [apply n_wk; apply H1|]. intros a.
  eapply n_exE; [apply n_wk; apply n_wk; apply H2|]. intros b.
  apply (n_exI (fun q => fand (rval h x q) (rval (pfork f g) x q)) p). apply f_pair; [hyp|].
  apply (n_eq _ _ _ _ (rval_proper_r (rfork f g) x ((fst p, snd p) : paprod F Y Z) p
                         (conj (PSet.peq_refl _) (PSet.peq_refl _)))).
  eapply f_comp; [|apply (K x (fst p) (snd p))]. apply f_pair.
  - eapply f_comp; [|apply (R1 x a (fst p))]. apply f_pair; [hyp|].
    eapply f_comp; [|apply (U1 x a (fst p))]. apply f_pair; [hyp|].
    eapply f_comp; [|apply (C1 x p (fst p))]. apply f_pair; [hyp|].
    apply (rval_intro (pexl Y Z) p p _ (fst p) (PSet.peq_refl _)); apply n_refl.
  - eapply f_comp; [|apply (R2 x b (snd p))]. apply f_pair; [hyp|].
    eapply f_comp; [|apply (U2 x b (snd p))]. apply f_pair; [hyp|].
    eapply f_comp; [|apply (C2 x p (snd p))]. apply f_pair; [hyp|].
    apply (rval_intro (pexr Y Z) p p _ (snd p) (PSet.peq_refl _)); apply n_refl.
Qed.

Definition PAP_Cartesian : @Cartesian PAP.
Proof.
  refine (@Build_Cartesian PAP (paprod F) (fun X Y Z f g => pfork f g) (fun X Y => pexl X Y)
            (fun X Y => pexr X Y) _ _).
  - intros X Y Z f f' Hf g g' Hg. exact (pfork_resp f f' g g' Hf Hg).
  - intros X Y Z f g h. split.
    + intros E. split.
      * exact (pm_eq_trans _ _ _ (pcomp_resp _ _ _ _ E (pm_eq_refl _)) (pexl_fork f g)).
      * exact (pm_eq_trans _ _ _ (pcomp_resp _ _ _ _ E (pm_eq_refl _)) (pexr_fork f g)).
    + intros [E1 E2]. exact (pfork_unique f g h E1 E2).
Defined.

(** ** Outils : valeurs, prédicats, cas *)

Lemma rval_proper_l {X Y : pa F} (R : X -> Y -> Prop) x x' y : x ≡ x' -> rval R x y ≡ rval R x' y.
Proof.
  intros H. apply fex_proper. intros p. apply fand_proper; [|apply PSet.peq_refl].
  apply leib_proper; [exact H|apply PSet.peq_refl].
Qed.

Definition pm_of {X : pa F} (q : ppred F X) : pmor X (fprop F) :=
  Build_pmor X (fprop F) (pp F X q) (pp_proper F X q).

Lemma n_case φ A B χ e0 e1 e2 :
  φ —[e0]→ for_ A B -> fand φ A —[e1]→ χ -> fand φ B —[e2]→ χ ->
  φ —[e_app (e_comp e0 (e_case (e_lam (e_comp (e_pair e_snd e_fst) e1))
                               (e_lam (e_comp (e_pair e_snd e_fst) e2)))) e_id]→ χ.
Proof.
  intros H0 H1 H2. apply (n_app φ φ χ); [|apply f_id].
  eapply f_comp; [exact H0|]. apply f_case.
  - apply f_lam. eapply f_comp; [apply f_pair; [apply f_snd|apply f_fst]|exact H1].
  - apply f_lam. eapply f_comp; [apply f_pair; [apply f_snd|apply f_fst]|exact H2].
Qed.

Lemma rval_id_intro {X : pa F} (x : X) φ : φ —[e_comp (e_pair (e_refl F) (e_refl F)) e_exI]→ rval (pid X) x x.
Proof. apply (rval_intro (pid X) x x x x (PSet.peq_refl x)); apply n_refl. Qed.

Lemma rval_id_elim {X : pa F} : exists e, forall x y : X, rval (pid X) x y —[e]→ L x y.
Proof.
  eexists. intros x y. eapply rval_elim; [apply f_id|]. intros d w H.
  apply (n_trans x d y); [hyp|]. apply (n_trans d w y); [|hyp].
  apply (n_eq _ _ _ _ (leib_proper F d d d w (PSet.peq_refl d) (PSet.peq_sym H))). apply n_refl.
Qed.

(** Décomposition d'une valeur de g ∘ f. *)
Lemma rval_decomp {X Y Z : pa F} (R : X -> Y -> Prop) (S : Y -> Z -> Prop) :
  exists e, forall x z, rval (rcomp R S) x z —[e]→ fex (fun y => fand (rval R x y) (rval S y z)).
Proof.
  eexists. intros x z. eapply rval_elim; [apply f_id|]. intros d w [y [H1 H2]].
  apply (n_exI (fun y => fand (rval R x y) (rval S y z)) y). apply f_pair.
  - apply (rval_intro R x d y y H1); [hyp|apply n_refl].
  - apply (rval_intro S y y z w H2); [apply n_refl|hyp].
Qed.

(** Si R w x (au sens méta), une valeur de S ∘ R en w est une valeur de S en x. *)
Lemma rval_after {W X Y : pa F} (R : W -> X -> Prop) (S : X -> Y -> Prop)
  (HR : forall c c' v, c ≡ c' -> R c v -> R c' v) (Hf : forall c v v', R c v -> R c v' -> v ≡ v') :
  exists e, forall w x y, R w x -> rval (rcomp R S) w y —[e]→ rval S x y.
Proof.
  eexists. intros w x y Hwx. eapply rval_elim; [apply f_id|]. intros d y0 [x0 [H1 H2]].
  eapply n_exE.
  - change (fex (fun s : {v | R d v} => L x (proj1_sig s))) with (Ppm R HR x d).
    apply (n_leib (Ppm R HR x) w d); [hyp|].
    apply (n_exI (fun s : {v | R w v} => L x (proj1_sig s)) (exist _ x Hwx)). apply n_refl.
  - intros [v Hv]. cbn [proj1_sig].
    apply (rval_intro S x x0 y y0 H2); [|hyp].
    apply (n_eq _ _ _ _ (leib_proper F x x v x0 (PSet.peq_refl x) (Hf d v x0 Hv H1))). hyp.
Qed.

(** ** Égalisateurs : (X, E(x) ∧ ∃y. f(x) ≃ y ∧ g(x) ≃ y) *)

Section Equalizer.

Context {X Y : pa F} (f g : pmap X Y).

Definition pequ : pa F.
Proof.
  refine (Build_pa F (pa_set F X) (fun x => fand (E x) (fex (fun y : Y => fand (rval f x y) (rval g x y)))) _).
  intros x x' H. apply fand_proper; [apply (pa_E_proper F X _ _ H)|].
  apply fex_proper. intros y. apply fand_proper; apply rval_proper_l; exact H.
Defined.

Definition pequ_inc : pmap pequ X :=
  pj (Build_pa_mor F pequ X (pmor_id (pa_set F X))
        (ex_intro (fun e => forall x : pequ, pa_E F pequ x —[e]→ pa_E F X (pmor_id (pa_set F X) x)) e_fst (fun _ => f_fst F _ _))).

Lemma pequ_eq : pm_eq (pcomp f pequ_inc) (pcomp g pequ_inc).
Proof.
  destruct (rval_comp pequ_inc f (pm_proper_r pequ_inc)) as [c1 C1].
  destruct (rval_comp pequ_inc g (pm_proper_r pequ_inc)) as [c2 C2].
  eexists. intros x. cbn [pa_E pequ].
  eapply n_exE; [apply f_snd|]. intros y.
  apply (n_exI (fun y => fand (rval (pcomp f pequ_inc) x y) (rval (pcomp g pequ_inc) x y)) y).
  apply f_pair.
  - eapply f_comp; [|apply (C1 x x y)]. apply f_pair; [|hyp].
    apply (rval_intro pequ_inc x x x x (PSet.peq_refl x)); apply n_refl.
  - eapply f_comp; [|apply (C2 x x y)]. apply f_pair; [|hyp].
    apply (rval_intro pequ_inc x x x x (PSet.peq_refl x)); apply n_refl.
Qed.

(** Factorisation : un h qui égalise f et g se relève (même graphe). *)
Definition pequ_lift {W : pa F} (h : pmap W X) (H : pm_eq (pcomp f h) (pcomp g h)) : pmap W pequ.
Proof.
  refine (Build_pmap W pequ (pm_rel h) (@pm_proper _ _ h) (@pm_func _ _ h) _ (pm_tot h)).
  destruct (pm_track h) as [et Ht]. destruct H as [e1 H1].
  destruct (rval_after h f (pm_proper_l h) (@pm_func _ _ h)) as [a1 A1].
  destruct (rval_after h g (pm_proper_l h) (@pm_func _ _ h)) as [a2 A2].
  eexists. intros w x Hwx. cbn [pa_E pequ]. apply f_pair; [exact (Ht w x Hwx)|].
  eapply n_exE; [apply H1|]. intros y.
  apply (n_exI (fun y => fand (rval f x y) (rval g x y)) y). apply f_pair.
  - eapply f_comp; [|apply (A1 w x y Hwx)]. hyp.
  - eapply f_comp; [|apply (A2 w x y Hwx)]. hyp.
Defined.

Lemma pequ_lift_fac {W : pa F} (h : pmap W X) (H : pm_eq (pcomp f h) (pcomp g h)) :
  pm_eq (pcomp pequ_inc (pequ_lift h H)) h.
Proof. apply pm_eq_incl. intros w x [x0 [H1 H2]]. exact (pm_proper_r h _ _ _ (PSet.peq_sym H2) H1). Qed.

(** L'inclusion est mono (à ∼ près) : la factorisation est unique. *)
Lemma pequ_mono {W : pa F} (k k' : pmap W pequ) :
  pm_eq (pcomp pequ_inc k) (pcomp pequ_inc k') -> pm_eq k k'.
Proof.
  intros [e H].
  destruct (rval_incl (rcomp k pequ_inc) k
              (fun w x '(ex_intro _ x0 (conj H1 H2)) => pm_proper_r k _ _ _ (PSet.peq_sym H2) H1)) as [i1 I1].
  destruct (rval_incl (rcomp k' pequ_inc) k'
              (fun w x '(ex_intro _ x0 (conj H1 H2)) => pm_proper_r k' _ _ _ (PSet.peq_sym H2) H1)) as [i2 I2].
  eexists. intros w. eapply n_exE; [apply H|]. intros x.
  apply (n_exI (fun x => fand (rval k w x) (rval k' w x)) x). apply f_pair.
  - eapply f_comp; [|apply (I1 w x)]. hyp.
  - eapply f_comp; [|apply (I2 w x)]. hyp.
Qed.

End Equalizer.

(** ** L'exponentielle faible : les fonctions partielles *)

(** Les fonctions partielles Y ⇀ Z (graphes respectueux et fonctionnels),
    comparées extensionnellement. *)
Record pgraph (Y Z : pset) := {
  pg :> Y -> Z -> Prop;
  pg_proper : forall y y' z z', y ≡ y' -> z ≡ z' -> pg y z -> pg y' z';
  pg_func : forall y z z', pg y z -> pg y z' -> z ≡ z'
}.

Arguments pg {Y Z} _ _ _.
Arguments pg_proper {Y Z} _ {y y' z z'} _ _ _.
Arguments pg_func {Y Z} _ {y z z'} _ _.

Definition pgset (Y Z : pset) : pset.
Proof.
  refine (Build_pset (pgraph Y Z) (fun φ ψ => forall y z, φ y z <-> ψ y z) _ _ _).
  - intros φ y z. reflexivity.
  - intros φ ψ H y z. symmetry. apply H.
  - intros φ ψ χ H1 H2 y z. rewrite H1. apply H2.
Defined.

(** E(φ) := ∀y. E(y) ⊃ ⋁_{z ∣ φ(y, z)} E(z) : φ est internement totale et suivie. *)
Definition paexpw (Y Z : pa F) : pa F.
Proof.
  refine (Build_pa F (pgset Y Z)
            (fun φ => fall (fun y : Y => fimp (E y) (fex (fun s : {z : Z | φ y z} => E (proj1_sig s))))) _).
  intros φ ψ H. apply fall_proper. intros y. apply fimp_proper; [apply PSet.peq_refl|].
  apply fex_sig_iff. intros z. apply H.
Defined.

Definition peval (Y Z : pa F) : pmap (paprod F (paexpw Y Z) Y) Z.
Proof.
  refine (Build_pmap (paprod F (paexpw Y Z) Y) Z (fun q z => pg (fst q) (snd q) z) _ _ _ _).
  - intros [φ y] [φ' y'] z z' [Hφ Hy] Hz H. cbn in *. apply Hφ. exact (pg_proper φ Hy Hz H).
  - intros [φ y] z z' H1 H2. exact (pg_func φ H1 H2).
  - eexists. intros [φ y] z H. cbn [fst snd pa_E paprod paexpw] in *.
    eapply n_exE.
    + apply (n_app _ (E y)); [|apply f_snd].
      eapply f_comp; [apply f_fst|].
      apply (f_inst F _ (fun y0 : Y => fimp (E y0) (fex (fun s : {z : Z | φ y0 z} => E (proj1_sig s)))) y).
    + intros [z' Hz']. cbn [proj1_sig].
      apply (n_eq _ _ _ _ (pa_E_proper F Z _ _ (pg_func φ Hz' H))). hyp.
  - eexists. intros [φ y]. cbn [fst snd pa_E paprod paexpw].
    eapply n_exE.
    + apply (n_app _ (E y)); [|apply f_snd].
      eapply f_comp; [apply f_fst|].
      apply (f_inst F _ (fun y0 : Y => fimp (E y0) (fex (fun s : {z : Z | φ y0 z} => E (proj1_sig s)))) y).
    + intros [z' Hz'].
      apply (n_exI (fun d : {d : paprod F (paexpw Y Z) Y | pdom (fun q z => pg (fst q) (snd q) z) d} =>
                      L ((φ, y) : paprod F (paexpw Y Z) Y) (proj1_sig d))
                   (exist _ ((φ, y) : paprod F (paexpw Y Z) Y) (ex_intro _ z' Hz'))).
      apply n_refl.
Defined.

Section Curry.

Context {X Y Z : pa F} (h : pmap (paprod F X Y) Z).

(** La section h(x, ·), une fonction partielle. *)
Definition hsec (x : X) : pgraph Y Z.
Proof.
  refine {| pg := fun y z => h ((x, y) : paprod F X Y) z |}.
  - intros y y' z z' Hy Hz H. exact (pm_proper h (x := (x, y) : paprod F X Y) (x' := (x, y') : paprod F X Y) (conj (PSet.peq_refl x) Hy) Hz H).
  - intros y z z' H1 H2. exact (pm_func h H1 H2).
Defined.

Lemma hsec_proper x x' : x ≡ x' -> forall y z, hsec x y z <-> hsec x' y z.
Proof.
  intros H y z. cbn. split; intros K.
  - exact (pm_proper_l h ((x, y) : paprod F X Y) ((x', y) : paprod F X Y) _ (conj H (PSet.peq_refl y)) K).
  - exact (pm_proper_l h ((x', y) : paprod F X Y) ((x, y) : paprod F X Y) _ (conj (PSet.peq_sym H) (PSet.peq_refl y)) K).
Qed.

(** Le prédicat u ↦ ⋁_{z ∣ h(u, z)} E(z), respectueux. *)
Definition Hpm : pmor (paprod F X Y) (fprop F) :=
  Build_pmor (paprod F X Y) (fprop F) (fun u => fex (fun s : {z : Z | h u z} => E (proj1_sig s)))
    (fun u u' Hu => fex_sig_iff _ _ (fun z => E z)
                      (fun z => conj (pm_proper_l h u u' z Hu) (pm_proper_l h u' u z (PSet.peq_sym Hu)))).

Definition pcurryw : pmap X (paexpw Y Z).
Proof.
  refine (Build_pmap X (paexpw Y Z) (fun x φ => φ ≡ hsec x) _ _ _ _).
  - intros x x' φ φ' Hx Hφ H y z. pose proof (hsec_proper x x' Hx y z) as K.
    specialize (Hφ y z). specialize (H y z). cbn in *. tauto.
  - intros x φ φ' H1 H2 y z. specialize (H1 y z). specialize (H2 y z). cbn in *. tauto.
  - destruct (pm_tot h) as [et Ht]. destruct (pm_track h) as [er Hr].
    eexists. intros x φ Hφ.
    apply (fent_eq_r _ _ _ _ (pa_E_proper F (paexpw Y Z) _ _ (PSet.peq_sym Hφ))).
    cbn [pa_E paexpw]. apply n_gen. intros y. apply n_lam.
    (* le contexte E(x) ∧ E(y) est E(x, y) *)
    eapply n_exE; [exact (Ht ((x, y) : paprod F X Y))|]. intros [d [z0 Hd]]. cbn [proj1_sig].
    change (fex (fun s : {z : Z | hsec x y z} => E (proj1_sig s))) with (Hpm ((x, y) : paprod F X Y)).
    apply (n_leib Hpm d ((x, y) : paprod F X Y)); [apply n_sym; hyp|].
    apply (n_exI (fun s : {z : Z | h d z} => E (proj1_sig s)) (exist _ z0 Hd)). cbn [proj1_sig].
    eapply f_comp; [|apply (Hr d z0 Hd)].
    change (E d) with (Epm (paprod F X Y) d).
    apply (n_leib (Epm (paprod F X Y)) ((x, y) : paprod F X Y) d); [hyp|]. apply f_fst.
  - exists (e_comp (e_refl F) e_exI). intros x.
    apply (n_exI (fun d : {d : X | pdom (fun (x0 : X) (φ : paexpw Y Z) => φ ≡ hsec x0) d} => L x (proj1_sig d))
                 (exist _ x (ex_intro (fun φ : paexpw Y Z => φ ≡ hsec x) (hsec x) (PSet.peq_refl _)))).
    apply n_refl.
Defined.

Definition pfirst {A B C : pa F} (k : pmap A B) : pmap (paprod F A C) (paprod F B C) :=
  pfork (pcomp k (pexl A C)) (pexr A C).

(** β : eval ∘ (curry h × id) ∼ h. La curryfication n'est pas unique :
    deux fonctions partielles qui ne diffèrent qu'en des points sans
    réalisateur conviennent toutes deux. *)
Lemma pcurryw_beta : pm_eq (pcomp (peval Y Z) (pfirst pcurryw)) h.
Proof.
  apply pm_eq_incl. intros [x y] z [[φ y'] [[[a [Ha Hφ]] Hy] H]]. cbn in *.
  apply (proj1 (Hφ y' z)) in H.
  exact (pm_proper_l h ((a, y') : paprod F X Y) ((x, y) : paprod F X Y) _ (conj Ha Hy) H).
Qed.

End Curry.

(** ** Le tripos *)

(** Réindexation le long d'une flèche partielle : f*(q)(x) := ∃y. f(x) ≃ y ∧ q(y). *)
Definition preidxP {X Y : pa F} (f : pmap X Y) (q : ppred F Y) : ppred F X :=
  Build_ppred F X (fun x => fex (fun y : Y => fand (rval f x y) (q y)))
    (fun x x' H => fex_proper _ _ _ (fun y => fand_proper F _ _ _ _ (rval_proper_l f x x' y H) (PSet.peq_refl _))).

Definition pap_hd : hyperdoctrine PAP.
Proof.
  refine (@Build_hyperdoctrine PAP (ppred F) (fun X => pple F)
            (fun X => @ple_refl _ (pa_hd F) X) (fun X => @ple_trans _ (pa_hd F) X)
            (fun X => ptop' F X) (fun X => pbot' F X) (fun X => pand' F) (fun X => por' F) (fun X => pimp' F)
            (fun X => @top_max _ (pa_hd F) X) (fun X => @bot_min _ (pa_hd F) X)
            (fun X => @and_l _ (pa_hd F) X) (fun X => @and_r _ (pa_hd F) X) (fun X => @and_intro _ (pa_hd F) X)
            (fun X => @or_l _ (pa_hd F) X) (fun X => @or_r _ (pa_hd F) X) (fun X => @or_elim _ (pa_hd F) X)
            (fun X => @imp_adj _ (pa_hd F) X)
            (fun X Y f q => preidxP f q) _ _ _ _ _ _ _ _ _).
  - (* reidx_proper *)
    intros X Y f g q H. change (pm_eq f g) in H. destruct H as [e1 H1].
    destruct (rval_uniq f (pm_proper_l f) (@pm_func _ _ f)) as [eu U].
    eexists. intros x. cbn [pp preidxP].
    eapply n_exE; [apply f_snd|]. intros y.
    eapply n_exE; [eapply f_comp; [apply n_wk; apply f_fst|apply H1]|]. intros y0.
    apply (n_exI (fun y => fand (rval g x y) (q y)) y0). apply f_pair; [hyp|].
    change (pp F Y q y0) with (pm_of q y0). apply (n_leib (pm_of q) y y0); [|hyp].
    eapply f_comp; [|apply (U x y y0)]. apply f_pair; hyp.
  - (* reidx_mono *)
    intros X Y f p q [e H]. destruct (rval_E f (pm_track f)) as [eE HE].
    eexists. intros x. cbn [pp preidxP].
    eapply n_exE; [apply f_snd|]. intros y.
    apply (n_exI (fun y => fand (rval f x y) (q y)) y). apply f_pair; [hyp|].
    eapply f_comp; [|apply (H y)]. apply f_pair; [|hyp].
    eapply f_comp; [|apply (HE x y)]. apply f_pair; hyp.
  - (* reidx_id *)
    intros X p. destruct (@rval_id_elim X) as [ei Ei]. split.
    + eexists. intros x. cbn [pp preidxP].
      eapply n_exE; [apply f_snd|]. intros y.
      change (pp F X p x) with (pm_of p x). apply (n_leib (pm_of p) y x); [|hyp].
      apply n_sym. eapply f_comp; [|apply (Ei x y)]. hyp.
    + eexists. intros x. cbn [pp preidxP].
      apply (n_exI (fun y => fand (rval (pid X) x y) (p y)) x). apply f_pair; [apply rval_id_intro|hyp].
  - (* reidx_comp *)
    intros X Y Z f g p. split.
    + destruct (rval_decomp g f) as [ed D].
      eexists. intros x. cbn [pp preidxP].
      eapply n_exE; [apply f_snd|]. intros z.
      eapply n_exE; [eapply f_comp; [|apply (D x z)]; hyp|]. intros y.
      apply (n_exI (fun y => fand (rval g x y) (fex (fun z => fand (rval f y z) (p z)))) y).
      apply f_pair; [hyp|].
      apply (n_exI (fun z => fand (rval f y z) (p z)) z). apply f_pair; hyp.
    + destruct (rval_comp g f (pm_proper_r g)) as [ec C].
      eexists. intros x. cbn [pp preidxP].
      eapply n_exE; [apply f_snd|]. intros y.
      eapply n_exE; [hyp|]. intros z.
      apply (n_exI (fun z => fand (rval (pcomp f g) x z) (p z)) z). apply f_pair; [|hyp].
      eapply f_comp; [|apply (C x y z)]. apply f_pair; hyp.
  - (* reidx_top *)
    intros X Y f. destruct (rval_tot f (pm_tot f)) as [et T].
    eexists. intros x. cbn [pp preidxP ptop'].
    eapply n_exE; [eapply f_comp; [apply f_fst|apply T]|]. intros y.
    apply (n_exI (fun y => fand (rval f x y) ftop) y). apply f_pair; [hyp|apply f_top].
  - (* reidx_bot *)
    intros X Y f. eexists. intros x. cbn [pp preidxP pbot'].
    eapply n_exE; [apply f_snd|]. intros y. hyp.
  - (* reidx_and *)
    intros X Y f p q. destruct (rval_uniq f (pm_proper_l f) (@pm_func _ _ f)) as [eu U].
    eexists. intros x. cbn [pp preidxP pand'].
    eapply n_exE; [eapply n_fst; apply f_snd|]. intros y.
    eapply n_exE; [apply n_wk; eapply n_snd; apply f_snd|]. intros y'.
    apply (n_exI (fun y => fand (rval f x y) (fand (p y) (q y))) y). apply f_pair; [hyp|].
    apply f_pair; [hyp|].
    change (pp F Y q y) with (pm_of q y). apply (n_leib (pm_of q) y' y); [|hyp].
    eapply f_comp; [|apply (U x y' y)]. apply f_pair; hyp.
  - (* reidx_or *)
    intros X Y f p q. eexists. intros x. cbn [pp preidxP por'].
    eapply n_exE; [apply f_snd|]. intros y.
    eapply n_case; [hyp| |].
    + eapply f_comp; [|apply f_inl].
      apply (n_exI (fun y => fand (rval f x y) (p y)) y). apply f_pair; hyp.
    + eapply f_comp; [|apply f_inr].
      apply (n_exI (fun y => fand (rval f x y) (q y)) y). apply f_pair; hyp.
  - (* reidx_imp *)
    intros X Y f p q. destruct (rval_uniq f (pm_proper_l f) (@pm_func _ _ f)) as [eu U].
    destruct (rval_tot f (pm_tot f)) as [et T]. split.
    + eexists. intros x. cbn [pp preidxP pimp'].
      eapply n_exE; [apply f_snd|]. intros y.
      apply n_lam. eapply n_exE; [apply f_snd|]. intros y'.
      apply (n_exI (fun y => fand (rval f x y) (q y)) y). apply f_pair; [hyp|].
      eapply n_app; [hyp|].
      change (pp F Y p y) with (pm_of p y). apply (n_leib (pm_of p) y' y); [|hyp].
      eapply f_comp; [|apply (U x y' y)]. apply f_pair; hyp.
    + eexists. intros x. cbn [pp preidxP pimp'].
      eapply n_exE; [eapply f_comp; [apply f_fst|apply T]|]. intros y0.
      apply (n_exI (fun y => fand (rval f x y) (fimp (p y) (q y))) y0). apply f_pair; [hyp|].
      apply n_lam.
      eapply n_exE.
      * eapply n_app; [hyp|].
        apply (n_exI (fun y => fand (rval f x y) (p y)) y0). apply f_pair; hyp.
      * intros y1. change (pp F Y q y0) with (pm_of q y0). apply (n_leib (pm_of q) y1 y0); [|hyp].
        eapply f_comp; [|apply (U x y1 y0)]. apply f_pair; hyp.
Defined.

(** La réindexation le long du graphe d'une fonction totale est la précomposition. *)
Lemma pj_reidx {X Y : pa F} (f : pa_mor F X Y) (q : ppred F Y) :
  pple F (preidxP (pj f) q) (preidx F f q) /\ pple F (preidx F f q) (preidxP (pj f) q).
Proof.
  split.
  - eexists. intros x. cbn [pp preidxP preidx].
    eapply n_exE; [apply f_snd|]. intros y.
    eapply rval_elim; [eapply n_fst; apply f_snd|]. intros d w Hw.
    change (pp F Y q (f x)) with (pm_of q (f x)). apply (n_leib (pm_of q) y (f x)); [|hyp].
    (* y =_L w, w ≡ f d, d =_L x *)
    apply (n_trans y w (f x)); [apply n_sym; hyp|].
    apply (n_eq _ _ _ _ (leib_proper F (f d) w (f x) (f x) (PSet.peq_sym Hw) (PSet.peq_refl _))).
    change (L (f d) (f x)) with (pm_of (Build_ppred F X (fun c => L (f c) (f x))
                                   (fun c c' Hc => leib_proper F _ _ _ _ (pfun_proper (pa_fun F X Y f) Hc) (PSet.peq_refl _))) d).
    apply (n_leib _ x d); [hyp|]. apply n_refl.
  - eexists. intros x. cbn [pp preidxP preidx].
    apply (n_exI (fun y => fand (rval (pj f) x y) (q y)) (f x)). apply f_pair; [|hyp].
    apply (rval_intro (pj f) x x (f x) (f x) (PSet.peq_refl _)); apply n_refl.
Qed.

Lemma reidxP_eq {X Y : pa F} (h k : pmap X Y) (q : ppred F Y) :
  pm_eq h k -> pple F (preidxP h q) (preidxP k q) /\ pple F (preidxP k q) (preidxP h q).
Proof.
  intros H. split.
  - exact (@reidx_proper _ pap_hd X Y h k q H).
  - exact (@reidx_proper _ pap_hd X Y k h q (pm_eq_sym _ _ H)).
Qed.

(** Transfert : si h ∼ pj f, h* = f*. *)
Lemma reidxP_pj {X Y : pa F} (h : pmap X Y) (f : pa_mor F X Y) (q : ppred F Y) :
  pm_eq h (pj f) -> pple F (preidxP h q) (preidx F f q) /\ pple F (preidx F f q) (preidxP h q).
Proof.
  intros H. destruct (reidxP_eq h (pj f) q H) as [A1 A2]. destruct (pj_reidx f q) as [B1 B2].
  split; eapply (@ple_trans _ (pa_hd F)); eassumption.
Qed.

(** Valeur de first f en (x', y). *)
Lemma rval_first {X' X Y : pa F} (f : pmap X' X) :
  exists e, forall (x' : X') (y : Y) (x : X),
    rval f x' x —[e]→ rval (pfirst (C := Y) f) ((x', y) : paprod F X' Y) ((x, y) : paprod F X Y).
Proof.
  destruct (rval_fork (rcomp (pexl X' Y) f) (pexr X' Y) (pm_proper_l (pexr X' Y))) as [ek K].
  destruct (rval_comp (pexl X' Y) f (pm_proper_r (pexl X' Y))) as [ec C].
  eexists. intros x' y x.
  eapply f_comp; [|apply (K ((x', y) : paprod F X' Y) x y)]. apply f_pair.
  - eapply f_comp; [|apply (C ((x', y) : paprod F X' Y) x' x)]. apply f_pair; [|apply f_id].
    apply (rval_intro (pexl X' Y) _ ((x', y) : paprod F X' Y) x' x' (PSet.peq_refl _)); apply n_refl.
  - apply (rval_intro (pexr X' Y) _ ((x', y) : paprod F X' Y) y y (PSet.peq_refl _)); apply n_refl.
Qed.

Lemma pfork_pj {X Y Z : pa F} (f : pa_mor F X Y) (g : pa_mor F X Z) :
  pm_eq (pfork (pj f) (pj g)) (pj (pa_fork F f g)).
Proof. apply pm_eq_incl. intros x p [H1 H2]. split; assumption. Qed.

Lemma pid_pj (X : pa F) : pm_eq (pid X) (pj (pa_id F X)).
Proof. apply pm_eq_incl. intros x y H. exact H. Qed.

Definition pap_tripos : @tripos PAP PAP_Terminal PAP_Cartesian.
Proof.
  refine (@Build_tripos PAP PAP_Terminal PAP_Cartesian pap_hd (pall F) (pexi F) _ _ _ _ (peqp F) _ _
            (paOm F) (psig F) (fun X p => pj (pchi F p)) _ _).
  - (* ∀ ⊣ *)
    intros X Y q p. destruct (pj_reidx (pa_exl F X Y) q) as [A1 A2].
    destruct (@tp_all_adj _ _ _ (pa_tripos F) X Y q p) as [B1 B2]. split.
    + intros H. apply B1. exact (@ple_trans _ (pa_hd F) _ _ _ _ A2 H).
    + intros H. exact (@ple_trans _ (pa_hd F) _ _ _ _ A1 (B2 H)).
  - (* ⊣ ∃ *)
    intros X Y p q. destruct (pj_reidx (pa_exl F X Y) q) as [A1 A2].
    destruct (@tp_ex_adj _ _ _ (pa_tripos F) X Y p q) as [B1 B2]. split.
    + intros H. exact (@ple_trans _ (pa_hd F) _ _ _ _ (B1 H) A2).
    + intros H. apply B2. exact (@ple_trans _ (pa_hd F) _ _ _ _ H A1).
  - (* Beck–Chevalley pour ∀ *)
    intros X X' Y f p.
    destruct (rval_tot f (pm_tot f)) as [et T]. destruct (@rval_first X' X Y f) as [ef Fi].
    destruct (rval_uniq (pfirst (C := Y) f) (pm_proper_l _) (@pm_func _ _ _)) as [eu U].
    eexists. intros x'. cbn [pp preidxP pall].
    eapply n_exE; [eapply f_comp; [apply f_fst|apply T]|]. intros x.
    apply (n_exI (fun x => fand (rval f x' x) (fall (fun y : Y => fimp (E y) (p ((x, y) : paprod F X Y))))) x).
    apply f_pair; [hyp|]. apply n_gen. intros y. apply n_lam.
    eapply n_exE.
    + eapply n_app; [|hyp].
      apply (n_inst (fun y0 : Y => fimp (E y0)
                       (fex (fun q => fand (rval (pfirst (C := Y) f) ((x', y0) : paprod F X' Y) q) (p q)))) y).
      apply n_wk. apply n_wk. apply f_snd.
    + intros q. change (pp F _ p ((x, y) : paprod F X Y)) with (pm_of p ((x, y) : paprod F X Y)).
      apply (n_leib (pm_of p) q ((x, y) : paprod F X Y)); [|hyp].
      eapply f_comp; [|apply (U ((x', y) : paprod F X' Y) q ((x, y) : paprod F X Y))]. apply f_pair; [hyp|].
      eapply f_comp; [|apply (Fi x' y x)]. hyp.
  - (* Beck–Chevalley pour ∃ *)
    intros X X' Y f p. destruct (@rval_first X' X Y f) as [ef Fi].
    eexists. intros x'. cbn [pp preidxP pexi].
    eapply n_exE; [apply f_snd|]. intros x.
    eapply n_exE; [hyp|]. intros y.
    apply (n_exI (fun y : Y => fand (E y) (fex (fun q => fand (rval (pfirst (C := Y) f) ((x', y) : paprod F X' Y) q) (p q)))) y).
    apply f_pair; [hyp|].
    apply (n_exI (fun q => fand (rval (pfirst (C := Y) f) ((x', y) : paprod F X' Y) q) (p q)) ((x, y) : paprod F X Y)).
    apply f_pair; [|hyp]. eapply f_comp; [|apply (Fi x' y x)]. hyp.
  - (* réflexivité *)
    intros A. destruct (reidxP_pj (pfork (pid A) (pid A)) (pa_fork F (pa_id F A) (pa_id F A)) (peqp F A)
                          (pm_eq_trans _ _ _ (pfork_resp _ _ _ _ (pid_pj A) (pid_pj A)) (pfork_pj _ _))) as [_ A2].
    exact (@ple_trans _ (pa_hd F) _ _ _ _ (@tp_eq_refl _ _ _ (pa_tripos F) A) A2).
  - (* minimalité *)
    intros A q H. destruct (reidxP_pj (pfork (pid A) (pid A)) (pa_fork F (pa_id F A) (pa_id F A)) q
                              (pm_eq_trans _ _ _ (pfork_resp _ _ _ _ (pid_pj A) (pid_pj A)) (pfork_pj _ _))) as [A1 _].
    apply (@tp_eq_least _ _ _ (pa_tripos F) A q). exact (@ple_trans _ (pa_hd F) _ _ _ _ H A1).
  - (* χ_p*(σ) ≤ p *)
    intros X p. destruct (pj_reidx (pchi F p) (psig F)) as [A1 _].
    exact (@ple_trans _ (pa_hd F) _ _ _ _ A1 (@tp_chi_l _ _ _ (pa_tripos F) X p)).
  - (* p ≤ χ_p*(σ) *)
    intros X p. destruct (pj_reidx (pchi F p) (psig F)) as [_ A2].
    exact (@ple_trans _ (pa_hd F) _ _ _ _ (@tp_chi_r _ _ _ (pa_tripos F) X p) A2).
Defined.

End PAP.

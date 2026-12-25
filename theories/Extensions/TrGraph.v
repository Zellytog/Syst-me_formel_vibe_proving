(** * Traductions par graphes : le théorème de traduction

    Le théorème de traduction général du § 14 du document récapitulatif :
    définitions, énoncés ([translation_theorem], [translation_fo_theorem])
    et preuves ([translation], [translation_first_order]), sans axiome.

    ** Plan de la preuve

    - Commutation syntaxique de la traduction avec les renommages, les
      traversées, l'application héréditaire et la substitution
      ([tr_vsubst]), sur le modèle de [Commute.v].
    - Forme canonique ([tr_canon_eq]) : la traduction substituée ne dépend
      que des graphes effectivement atteints par les variables ; elle
      repose sur la traduction des η-expansés ([trtms_eta]).
    - Équations des graphes : variable ([trv_tvar]), symbole ([trv_tsym]),
      argument appliqué ([gapp_trtms]), formule ([trv_P]), substitution
      ([ltrv_vsubst]).
    - Monotonie de la relation logique dans les extensions de monde
      ([RelG_mono], [RelA_mono]) et lemme fondamental ([fundamental]) :
      des substitutions reliées donnent des traductions reliées.
    - Le théorème, par récurrence sur la dérivation : axiome, conversion
      ([conv_ok]), règle ([rules_ok], les prémisses étant obtenues dans
      toute extension par l'hypothèse de récurrence).
    - Le premier ordre : les singletons sont bons ([sings_good]) grâce à
      la symétrie et à la transitivité de E ([per_ok]).

    ** Les symboles logiques standard

    Pour les symboles logiques de L1, les obligations sont remplies une
    fois pour toutes, symbole par symbole ([gab_ok1]) et règle par règle
    ([rule_ok]), dès que leur gabarit est le gabarit standard :
    - connecteurs ⇒, ∧, ∨, ⊤, ⊥ envoyés sur ceux de L2 ([std_bin], [Cst]) :
      [imp_gab_ok], [imp_rules_ok], …, et le tiers exclu ([em_rules_ok]) ;
    - ∀x : s. φ ↦ ∀x⃗. D_s(x⃗) ⇒ φ(sing x⃗) et ∃ de même avec ∧ ([gab_all],
      [gab_ex]) : [all_gab_ok], [all_rules_ok], [ex_gab_ok], [ex_rules_ok] ;
    - t =_s u ↦ ∃x⃗ y⃗. t(x⃗) ∧ u(y⃗) ∧ E_s(x⃗, y⃗) ([gab_eq]) : [eq_gab_ok],
      [eq_rules_ok] ;
    pour s ≠ P1 et E_s équivalence partielle ([per_ok]). Le graphe d'une
    variable de valeurs est le singleton [sing], relié à tout graphe bon
    qui contient ses valeurs ([sing_rel]).

    ** Les conversions

    [conv_ok_generated] : si le calcul de L1 est engendré par des règles,
    il suffit que chaque règle relie les traductions de ses deux membres
    ([relconv]). La preuve passe par le système de calcul [relsys] des
    termes à traductions reliées, qui demande que la relation logique soit
    une équivalence partielle à toute spécification ([RelG_per]).

    ** Les données d'une traduction τ : L1 → L2

    - Chaque sorte s de L1 reçoit un **bloc** Γ_s de sortes quantifiables de
      L2 (ses « valeurs » : plusieurs variables pour un produit) et une
      **égalité** E_s(x⃗, y⃗), formule de L2 ; le **domaine** est la partie
      réflexive, D_s(x⃗) := E_s(x⃗, x⃗) (E_s est une équivalence partielle).
      La sorte des propositions P1 a un bloc vide.
    - Un terme de L1 se traduit par son **graphe** : une formule de L2 dont
      les variables libres sont les valeurs du résultat. Un argument d'une
      spécification [σ⃗] → s (un corps sous des lieurs) se traduit par une
      **variable de graphe** de spécification [Γ_s, gspec σ⃗] → O : les
      variables liées du corps deviennent elles-mêmes des graphes.
      Une formule (sorte P1) se traduit en formule.
    - Chaque symbole f de L1, de spécification [σ₁, …, σₖ] → s, reçoit un
      **gabarit** G_f : une formule de L2 dont les variables libres sont
      les valeurs du résultat (Γ_s) et une variable de graphe par argument.
      τ(f(a⃗)) := G_f[τ(a⃗)] : la traduction est une interprétation de
      signatures, les spécifications étant changées par [gspec].
      Les symboles logiques de L1 sont des symboles comme les autres ;
      leurs gabarits standard (∀ relativisé par D, = traduit par E) et les
      preuves de leurs obligations feront l'objet d'un lemme à part.

    ** Ce qu'on demande (les obligations)

    Une **relation logique de Kripke** [RelG] dit quand deux graphes
    « dénotent la même chose » : à une sorte de valeurs, ils sont totaux et
    reliés par E ; à la sorte des propositions, équivalents ; à une
    spécification d'ordre supérieur, ils envoient des arguments reliés sur
    des résultats reliés, dans toute extension du monde (contexte et
    hypothèses). Un graphe est **bon** s'il est relié à lui-même.

    1. E_s est symétrique et transitive ([per_ok]) ;
    2. chaque gabarit est bon ([gab_ok]) ;
    3. deux termes convertibles de L1 ont des traductions reliées
       ([conv_ok]) ;
    4. chaque règle de L1, traduite, est admissible dans L2 pour des
       instances bonnes ([rules_ok]).

    ** L'énoncé

    [translation_sound] : si L1 ⊢ Γ | Ξ ⊢ φ, alors pour toute substitution
    bonne g des variables de Γ par des graphes de L2,
    L2 ⊢ Ξ₂, τ(Ξ)[g] ⊢ τ(φ)[g]. Le cas des contextes du premier ordre
    ([translation_fo]) : L2 ⊢ x⃗ | D(x⃗), τ(Ξ) ⊢ τ(φ), chaque variable x de
    sorte s devenant un bloc x⃗ de valeurs. *)

From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import Lia.
From SF.Syntax Require Import Spec Terms Renaming Traversal Eta Composition Vectors.
From SF.Calculus Require Import System Rules.
From SF.Logic Require Import Judgment Propositional.
From SF.Functional Require Import Arrow.
From SF.Quantifiers Require Import Quant.
From SF.Extensions Require Import Commute.

Local Notation ι a := (Spec [] a).

Section TrGraph.

Context {Srt1 Srt2 : Type} {Sym1 : spec Srt1 -> Type} {Sym2 : spec Srt2 -> Type}.
Context (L1 : logic Sym1) (L2 : logic Sym2).

Local Notation P1 := (l_prop Sym1 L1).
Local Notation P2 := (l_prop Sym2 L2).
Local Notation tm1 := (Terms.tm Sym1).
Local Notation tm2 := (Terms.tm Sym2).
Local Notation form1 := (form Sym1 P1).
Local Notation form2 := (form Sym2 P2).
Local Notation args2 := (Terms.args Sym2).

(** Égalité décidable des sortes de L1 (pour distinguer P1). *)
Context (eqs1 : forall a b : Srt1, {a = b} + {a <> b}).

(** ** La logique cible : connecteurs, quantificateurs aux sortes des blocs *)

Context {HI : @HasImp Srt2 Sym2 P2} {HA : @HasAnd Srt2 Sym2 P2} {HT : @HasTop Srt2 Sym2 P2}.
Context (Q2 : Srt2 -> Type)
        (qall : forall a, Q2 a -> HasForall Sym2 P2 a)
        (qex : forall a, Q2 a -> HasExists Sym2 P2 a).

(** Une sorte de L2 avec la donnée de ses quantificateurs. *)
Definition qsort : Type := { a : Srt2 & Q2 a }.

Definition blk (K : list qsort) : ctx Srt2 := map (fun k => ι (projT1 k)) K.

Definition All1 (k : qsort) {Γ} (φ : form2 (ι (projT1 k) :: Γ)) : form2 Γ :=
  @All _ Sym2 P2 (projT1 k) (qall _ (projT2 k)) Γ φ.
Definition Ex1 (k : qsort) {Γ} (φ : form2 (ι (projT1 k) :: Γ)) : form2 Γ :=
  @Ex _ Sym2 P2 (projT1 k) (qex _ (projT2 k)) Γ φ.

(** ∀x⃗ et ∃x⃗ sur un bloc. *)
Fixpoint Alls (K : list qsort) {Γ} : form2 (blk K ++ Γ) -> form2 Γ :=
  match K return form2 (blk K ++ Γ) -> form2 Γ with
  | [] => fun φ => φ
  | k :: K' => fun φ => Alls K' (All1 k φ)
  end.

Fixpoint Exs (K : list qsort) {Γ} : form2 (blk K ++ Γ) -> form2 Γ :=
  match K return form2 (blk K ++ Γ) -> form2 Γ with
  | [] => fun φ => φ
  | k :: K' => fun φ => Exs K' (Ex1 k φ)
  end.

Definition Iff {Γ} (φ ψ : form2 Γ) : form2 Γ := And (Imp φ ψ) (Imp ψ φ).

(** ** Les blocs et les spécifications de graphes *)

Context (vblk : Srt1 -> list qsort).

(** Le contexte des valeurs d'une sorte. *)
Definition A (s : Srt1) : ctx Srt2 := blk (vblk s).

(** La spécification du graphe d'un corps de spécification [σ⃗] → s :
    les valeurs du résultat, puis un graphe par variable liée. *)
Fixpoint gspec (σ : spec Srt1) : spec Srt2 :=
  match σ with Spec D s => Spec (A s ++ map gspec D) P2 end.

(** Les variables de L1 vont sur des variables de graphe. *)
Definition genv (Γ : ctx Srt1) (Γ' : ctx Srt2) : Type := forall σ, var Γ σ -> var Γ' (gspec σ).

Fixpoint vmapg {D σ} (z : var D σ) : var (map gspec D) (gspec σ) :=
  match z in var D0 σ0 return var (map gspec D0) (gspec σ0) with
  | vz => vz
  | vs z' => vs (vmapg z')
  end.

Definition gid (Γ : ctx Srt1) : genv Γ (map gspec Γ) := fun σ x => vmapg x.

(** Sous les lieurs D d'un argument dont le graphe a les valeurs V. *)
Definition genv_up {Γ Γ'} (V : ctx Srt2) (D : ctx Srt1) (ρ : genv Γ Γ') :
  genv (D ++ Γ) ((V ++ map gspec D) ++ Γ') :=
  fun τ x => match vsplit D x with
             | inl z => vl Γ' (vr V (vmapg z))
             | inr y => vr (V ++ map gspec D) (ρ τ y)
             end.

Definition zeta_up {Γ'} (V B : ctx Srt2) : ren V ((V ++ B) ++ Γ') := fun τ z => vl Γ' (vl B z).

(** ** Les données d'une traduction *)

Record transl := {
  (** le bloc de P1 est vide *)
  tl_P : forall σ, var (A P1) σ -> False;
  (** l'égalité E_s(x⃗, y⃗) *)
  tl_eq : forall s, form2 (A s ++ A s);
  (** le gabarit de chaque symbole : valeurs du résultat, puis un graphe
      par argument *)
  tl_gab : forall σ, Sym1 σ -> form2 (A (cod σ) ++ map gspec (dom σ))
}.

Context (T : transl).

(** ** La traduction des termes

    [tr t Γ' ρ ζ] : le graphe de t, les variables de t étant envoyées par
    ρ sur des variables de graphe de Γ', et les valeurs du résultat par ζ
    sur des variables de Γ'. *)

Definition gvar {Γ'} (σ : spec Srt1) :
  var Γ' (gspec σ) -> args2 Γ' (A (cod σ) ++ map gspec (dom σ)) -> form2 Γ' :=
  match σ with Spec D s => fun X a => @tvar _ Sym2 Γ' (Spec (A s ++ map gspec D) P2) X a end.

Definition gbody {Γ'} (σ : spec Srt1) :
  tm2 ((A (cod σ) ++ map gspec (dom σ)) ++ Γ') P2 -> tms Sym2 Γ' (gspec σ) :=
  match σ with Spec D s => fun k => k end.

Definition vals {Γ'} (s : Srt1) (ζ : ren (A s) Γ') : args2 Γ' (A s) :=
  etas (Sym := Sym2) (A s) ζ.

Fixpoint tr {Γ s} (t : tm1 Γ s) {struct t} :
  forall Γ', genv Γ Γ' -> ren (A s) Γ' -> form2 Γ' :=
  match t in Terms.tm _ Γ0 s0 return forall Γ', genv Γ0 Γ' -> ren (A s0) Γ' -> form2 Γ' with
  | @tvar _ _ Γ0 σ x a => fun Γ' ρ ζ =>
      gvar σ (ρ σ x) (vcat (A (cod σ)) (vals (cod σ) ζ) (tra a Γ' ρ))
  | @tsym _ _ Γ0 σ f a => fun Γ' ρ ζ =>
      vsubst (tl_gab T σ f) (vcat (A (cod σ)) (vals (cod σ) ζ) (tra a Γ' ρ))
  end
with tra {Γ Θ} (a : Terms.args Sym1 Γ Θ) {struct a} :
  forall Γ', genv Γ Γ' -> args2 Γ' (map gspec Θ) :=
  match a in Terms.args _ Γ0 Θ0 return forall Γ', genv Γ0 Γ' -> args2 Γ' (map gspec Θ0) with
  | anil => fun _ _ => anil
  | @acons _ _ Γ0 σ Θ0 u a' => fun Γ' ρ =>
      @acons _ Sym2 Γ' (gspec σ) (map gspec Θ0)
        (gbody σ (tr u _ (genv_up (A (cod σ)) (dom σ) ρ) (zeta_up (A (cod σ)) (map gspec (dom σ)))))
        (tra a' Γ' ρ)
  end.

(** Le graphe de t, ses variables étant substituées par des graphes : les
    valeurs du résultat sont les premières variables. *)
Definition trv {Γ s} (t : tm1 Γ s) {G} (ρ : genv Γ G) {Δ} (v : vec Sym2 G Δ) : form2 (A s ++ Δ) :=
  vsubst (tr t (A s ++ G) (fun σ x => vr (A s) (ρ σ x)) (fun τ z => vl G z))
    (vcat (A s) (vals s (fun τ z => vl Δ z)) (vren v (wk (A s)))).

(** La traduction d'une formule. *)
Definition ltr {Γ} (φ : form1 Γ) {G} (ρ : genv Γ G) : form2 G :=
  tr φ G ρ (fun σ z => False_rect _ (tl_P T σ z)).

Definition ltrv {Γ} (φ : form1 Γ) {G} (ρ : genv Γ G) {Δ} (v : vec Sym2 G Δ) : form2 Δ :=
  vsubst (ltr φ ρ) v.

(** ** Égalité et domaine sur des blocs de variables *)

(** E_s(x⃗, y⃗), les deux blocs étant donnés par des renommages. *)
Definition Evv {Δ} (s : Srt1) (x y : ren (A s) Δ) : form2 Δ :=
  vsubst (tl_eq T s) (vcat (A s) (vals s x) (vals s y)).

(** D_s(x⃗) := E_s(x⃗, x⃗). *)
Definition Dv {Δ} (s : Srt1) (x : ren (A s) Δ) : form2 Δ := Evv s x x.

(** Les trois blocs d'un contexte A ++ (A ++ Δ) et A ++ (A ++ (A ++ Δ)). *)
Definition b1 {V Δ : ctx Srt2} : ren V (V ++ Δ) := fun τ z => vl Δ z.
Definition b2 {V Δ : ctx Srt2} : ren V (V ++ (V ++ Δ)) := fun τ z => vr V (vl Δ z).
Definition b3 {V Δ : ctx Srt2} : ren V (V ++ (V ++ (V ++ Δ))) := fun τ z => vr V (vr V (vl Δ z)).

(** ** La relation logique *)

(** Les mondes : un contexte et des hypothèses ; une extension renomme le
    contexte et ajoute des hypothèses. *)
Definition ext {Δ} (Ξ : list (form2 Δ)) {Δ'} (ρ : ren Δ Δ') (Ξ' : list (form2 Δ')) : Prop :=
  incl (map (fun φ => ren_tm φ ρ) Ξ) Ξ'.

Definition prov2 {Δ} (Ξ : list (form2 Δ)) (φ : form2 Δ) : Prop := provable L2 Δ Ξ φ.

(** Deux graphes de valeurs B, B' (de valeurs A s, dans Δ) sont reliés :
    à la sorte P1, équivalents ; sinon, totaux et reliés par E. *)
Definition RelV (s : Srt1) {Δ} (Ξ : list (form2 Δ)) (B B' : form2 (A s ++ Δ)) : Prop :=
  if eqs1 s P1 then prov2 Ξ (Alls (vblk s) (Iff B B'))
  else
    prov2 Ξ (Exs (vblk s) (And (Dv s b1) B)) /\
    prov2 Ξ (Exs (vblk s) (And (Dv s b1) B')) /\
    prov2 Ξ (Alls (vblk s) (Alls (vblk s)
      (Imp (ren_tm B (upr (A s) (wk (A s))))
           (Imp (ren_tm B' (fun τ x => match vsplit (A s) x with
                                          | inl z => vr (A s) (vl Δ z)
                                          | inr y => vr (A s) (vr (A s) y)
                                          end))
                (Evv s b1 b2))))).

(** Appliquer un graphe R de spécification gspec (Spec D s) à des graphes
    d'arguments g, dans une extension ρ : un graphe de valeurs. *)
Definition gapp {Δ D s} (R : tm2 ((A s ++ map gspec D) ++ Δ) P2) {Δ'} (ρ : ren Δ Δ')
  (g : args2 Δ' (map gspec D)) : form2 (A s ++ Δ') :=
  vsubst (ren_tm R (upr (A s ++ map gspec D) ρ))
    (vcat (A s ++ map gspec D)
       (vcat (A s) (vals s (fun τ z => vl Δ' z)) (vren g (wk (A s))))
       (etas (Sym := Sym2) (Ξ := A s ++ Δ') Δ' (fun τ y => vr (A s) y))).

(** La relation logique de Kripke sur les graphes, par récurrence sur la
    spécification. *)
Fixpoint RelG (σ : spec Srt1) {struct σ} :
  forall Δ, list (form2 Δ) -> tms Sym2 Δ (gspec σ) -> tms Sym2 Δ (gspec σ) -> Prop :=
  match σ return forall Δ, list (form2 Δ) -> tms Sym2 Δ (gspec σ) -> tms Sym2 Δ (gspec σ) -> Prop with
  | Spec D s => fun Δ Ξ R R' =>
      forall Δ' (ρ : ren Δ Δ') (Ξ' : list (form2 Δ')), ext Ξ ρ Ξ' ->
      forall g g' : args2 Δ' (map gspec D),
      (fix RelA (D0 : list (spec Srt1)) : args2 Δ' (map gspec D0) -> args2 Δ' (map gspec D0) -> Prop :=
         match D0 return args2 Δ' (map gspec D0) -> args2 Δ' (map gspec D0) -> Prop with
         | [] => fun _ _ => True
         | δ :: D1 => fun a a' => RelG δ Δ' Ξ' (ahd a) (ahd a') /\ RelA D1 (atl a) (atl a')
         end) D g g' ->
      RelV s Ξ' (gapp R ρ g) (gapp R' ρ g')
  end.

(** La même, composante par composante, sur des vecteurs de graphes. *)
Fixpoint RelA (D : list (spec Srt1)) {Δ} (Ξ : list (form2 Δ)) :
  args2 Δ (map gspec D) -> args2 Δ (map gspec D) -> Prop :=
  match D return args2 Δ (map gspec D) -> args2 Δ (map gspec D) -> Prop with
  | [] => fun _ _ => True
  | δ :: D1 => fun a a' => RelG δ Δ Ξ (ahd a) (ahd a') /\ RelA D1 Ξ (atl a) (atl a')
  end.

(** Un vecteur de graphes est bon s'il est relié à lui-même. *)
Definition good (D : list (spec Srt1)) {Δ} (Ξ : list (form2 Δ)) (g : args2 Δ (map gspec D)) : Prop :=
  RelA D Ξ g g.

(** ** Les obligations *)

(** 1. E_s est une équivalence partielle (pour s ≠ P1). *)
Definition per_ok : Prop :=
  forall s, s <> P1 ->
    prov2 (Δ := A s ++ (A s ++ [])) [Evv s b1 b2] (Evv s b2 b1) /\
    prov2 (Δ := A s ++ (A s ++ (A s ++ []))) [Evv s b1 b2; Evv s b2 b3] (Evv s b1 b3).

(** 2. Chaque gabarit envoie des arguments reliés sur des valeurs reliées. *)
Definition gab_inst {σ} (f : Sym1 σ) {Δ} (g : args2 Δ (map gspec (dom σ))) : form2 (A (cod σ) ++ Δ) :=
  vsubst (tl_gab T σ f)
    (vcat (A (cod σ)) (vals (cod σ) (fun τ z => vl Δ z)) (vren g (wk (A (cod σ))))).

Definition gab_ok : Prop :=
  forall σ (f : Sym1 σ) Δ (Ξ : list (form2 Δ)) (g g' : args2 Δ (map gspec (dom σ))),
    RelA (dom σ) Ξ g g' -> RelV (cod σ) Ξ (gab_inst f g) (gab_inst f g').

(** 3. Deux termes convertibles ont des traductions reliées, pour des
    substitutions reliées. *)
Definition conv_ok : Prop :=
  forall Γ s (t u : tm1 Γ s), conv (l_calc Sym1 L1) t u ->
  forall Δ (Ξ : list (form2 Δ)) (g g' : args2 Δ (map gspec Γ)),
    RelA Γ Ξ g g' -> RelV s Ξ (trv t (gid Γ) g) (trv u (gid Γ) g').

(** 4. Chaque règle de L1, traduite, est admissible dans L2 pour une
    instance bonne : si chaque prémisse traduite est dérivable dans toute
    extension, pour tous les graphes bons de ses variables propres, alors
    la conclusion traduite l'est. *)

(** Les variables de E ++ Θ, vers les graphes de E puis ceux de Θ. *)
Definition genv_app (E Θ : ctx Srt1) : genv (E ++ Θ) (map gspec E ++ map gspec Θ) :=
  fun σ x => match vsplit E x with
             | inl z => vl (map gspec Θ) (vmapg z)
             | inr y => vr (map gspec E) (vmapg y)
             end.

Definition rule_ok (r : drule Sym1 P1) : Prop :=
  forall Δ (Ξ : list (form2 Δ)) (w : args2 Δ (map gspec (d_ctx r))),
    good (d_ctx r) Ξ w ->
    (forall p, In p (d_prems r) ->
       forall Δ' (ρ : ren Δ Δ') (Ξ' : list (form2 Δ')), ext Ξ ρ Ξ' ->
       forall e : args2 Δ' (map gspec (p_ext p)), good (p_ext p) Ξ' e ->
       prov2 (Ξ' ++ map (fun h => ltrv h (genv_app (p_ext p) (d_ctx r)) (vcat _ e (vren w ρ))) (p_hyps p))
             (ltrv (p_goal p) (genv_app (p_ext p) (d_ctx r)) (vcat _ e (vren w ρ)))) ->
    prov2 Ξ (ltrv (d_concl r) (gid (d_ctx r)) w).

Definition rules_ok : Prop := forall i, rule_ok (l_rules Sym1 L1 i).

Definition obligations : Prop := per_ok /\ gab_ok /\ conv_ok /\ rules_ok.

(** ** Le théorème de traduction (énoncé) *)

(** Toute dérivation de L1 se traduit, pour toute substitution bonne de ses
    variables par des graphes de L2. *)
Definition translation_sound : Prop :=
  forall Γ (Ξ : list (form1 Γ)) φ, provable L1 Γ Ξ φ ->
  forall Δ (Ξ2 : list (form2 Δ)) (g : args2 Δ (map gspec Γ)), good Γ Ξ2 g ->
  prov2 (Ξ2 ++ map (fun ψ => ltrv ψ (gid Γ) g) Ξ) (ltrv φ (gid Γ) g).

(** ** Le cas des contextes du premier ordre *)

(** Le contexte des blocs de valeurs pour des variables de sortes S. *)
Fixpoint bctx (S : list Srt1) : ctx Srt2 :=
  match S with [] => [] | s :: S' => A s ++ bctx S' end.

Definition ctx_of (S : list Srt1) : ctx Srt1 := map (fun s => ι s) S.

(** Le bloc de la première variable, et l'affaiblissement des suivantes. *)
Definition bhead {s S} : ren (A s) (bctx (s :: S)) := fun τ z => vl (bctx S) z.
Definition btail {s S} : ren (bctx S) (bctx (s :: S)) := fun τ y => vr (A s) y.

(** Le graphe singleton de la valeur x⃗ : y⃗ ↦ E_s(x⃗, y⃗). *)
Definition sing {Δ} (s : Srt1) (x : ren (A s) Δ) : tms Sym2 Δ (gspec (ι s)) :=
  vsubst (tl_eq T s)
    (vcat (A s)
       (vals s (fun τ z => vr (A s ++ []) (x τ z)))
       (vals s (fun τ z => vl Δ (vl [] z)))).

(** La substitution des variables de S par les singletons de leurs blocs. *)
Fixpoint sings (S : list Srt1) : args2 (bctx S) (map gspec (ctx_of S)) :=
  match S return args2 (bctx S) (map gspec (ctx_of S)) with
  | [] => anil
  | s :: S' =>
      @acons _ Sym2 (bctx (s :: S')) (gspec (ι s)) _ (sing s bhead)
        (vren (sings S') btail)
  end.

(** Les hypothèses de domaine D_s(x⃗) des blocs. *)
Fixpoint doms (S : list Srt1) : list (form2 (bctx S)) :=
  match S return list (form2 (bctx S)) with
  | [] => []
  | s :: S' => Dv s bhead :: map (fun φ => ren_tm φ btail) (doms S')
  end.

(** Si L1 ⊢ x : S | Ξ ⊢ φ (variables de sortes autres que P1), alors
    L2 ⊢ x⃗ | D(x⃗), τ(Ξ) ⊢ τ(φ). *)
Definition translation_fo : Prop :=
  forall (S : list Srt1) (Ξ : list (form1 (ctx_of S))) φ,
    Forall (fun s => s <> P1) S -> provable L1 (ctx_of S) Ξ φ ->
    prov2 (doms S ++ map (fun ψ => ltrv ψ (gid _) (sings S)) Ξ) (ltrv φ (gid _) (sings S)).


(** * Preuves *)

(** ** Équations de la traduction *)

Definition trtms {Γ σ} (u : tms Sym1 Γ σ) Γ' (ρ : genv Γ Γ') : tms Sym2 Γ' (gspec σ) :=
  match σ as σ0 return tms Sym1 Γ σ0 -> tms Sym2 Γ' (gspec σ0) with
  | Spec D c => fun u => tr u ((A c ++ map gspec D) ++ Γ') (genv_up (A c) D ρ)
                            (zeta_up (A c) (map gspec D))
  end u.

Lemma trtms_Spec {Γ D c} (u : tms Sym1 Γ (Spec D c)) Γ' (ρ : genv Γ Γ') :
  trtms u Γ' ρ = tr u ((A c ++ map gspec D) ++ Γ') (genv_up (A c) D ρ) (zeta_up (A c) (map gspec D)).
Proof. reflexivity. Qed.

Lemma tr_tvar {Γ D c} (x : var Γ (Spec D c)) (a : Terms.args Sym1 Γ D) Γ' ρ ζ :
  tr (tvar x a) Γ' ρ ζ
  = @tvar _ Sym2 Γ' (Spec (A c ++ map gspec D) P2) (ρ _ x) (vcat (A c) (vals c ζ) (tra a Γ' ρ)).
Proof. reflexivity. Qed.

Lemma tr_tsym {Γ σ} (f : Sym1 σ) (a : Terms.args Sym1 Γ (dom σ)) Γ' ρ ζ :
  tr (tsym f a) Γ' ρ ζ = vsubst (tl_gab T σ f) (vcat (A (cod σ)) (vals (cod σ) ζ) (tra a Γ' ρ)).
Proof. reflexivity. Qed.

Lemma tra_acons {Γ σ Θ} (u : tms Sym1 Γ σ) (a : Terms.args Sym1 Γ Θ) Γ' (ρ : genv Γ Γ') :
  tra (acons u a) Γ' ρ = @acons _ Sym2 Γ' (gspec σ) _ (trtms u Γ' ρ) (tra a Γ' ρ).
Proof. destruct σ; reflexivity. Qed.

Lemma genv_up_vl {Γ Γ'} V D (ρ : genv Γ Γ') {σ} (z : var D σ) :
  genv_up V D ρ σ (vl Γ z) = vl Γ' (vr V (vmapg z)).
Proof. unfold genv_up; rewrite vsplit_vl; reflexivity. Qed.

Lemma genv_up_vr {Γ Γ'} V D (ρ : genv Γ Γ') {σ} (y : var Γ σ) :
  genv_up V D ρ σ (vr D y) = vr (V ++ map gspec D) (ρ σ y).
Proof. unfold genv_up; rewrite vsplit_vr; reflexivity. Qed.

#[local] Hint Rewrite @genv_up_vl @genv_up_vr : vsimpl.

(** ** Vecteurs concaténés *)

Lemma aget_vcat_l' {Δ} {Θ Γ : ctx Srt2} {σ} (z : var Θ σ) (a : args2 Δ Θ) (b : args2 Δ Γ) :
  aget (vl Γ z) (vcat Θ a b) = aget z a.
Proof. apply aget_vcat_l. Qed.

Lemma vcat_ext {Δ} (Θ : ctx Srt2) {Γ} (a a' : args2 Δ Θ) (b b' : args2 Δ Γ) :
  a = a' -> b = b' -> vcat Θ a b = vcat Θ a' b'.
Proof. intros -> ->; reflexivity. Qed.

Lemma ren_args_vcat (Θ : ctx Srt2) {Δ Γ} (a : args2 Δ Θ) (b : args2 Δ Γ) {Δ'} (ξ : ren Δ Δ') :
  ren_args (vcat Θ a b) ξ = vcat Θ (ren_args a ξ) (ren_args b ξ).
Proof.
  apply args_ext; intros τ x. rewrite aget_ren. vcase x.
  - rewrite !aget_vcat_l, aget_ren. reflexivity.
  - rewrite !aget_vcat_r, aget_ren. reflexivity.
Qed.

Lemma trav_args_vcat (Θ : ctx Srt2) {Δ Γ} (a : args2 Δ Θ) (b : args2 Δ Γ) {Δ'} (K : kit Sym2 Δ Δ') :
  trav_args (vcat Θ a b) K = vcat Θ (trav_args a K) (trav_args b K).
Proof.
  apply args_ext; intros τ x. rewrite aget_trav. vcase x.
  - rewrite !aget_vcat_l, aget_trav. reflexivity.
  - rewrite !aget_vcat_r, aget_trav. reflexivity.
Qed.

Lemma vals_ext {Γ'} s (ζ ζ' : ren (A s) Γ') :
  (forall τ z, ζ τ z = ζ' τ z) -> vals s ζ = vals s ζ'.
Proof. intros H; apply etas_ext, H. Qed.

Lemma ren_vals {Γ'} s (ζ : ren (A s) Γ') {Δ'} (ξ : ren Γ' Δ') :
  ren_args (vals s ζ) ξ = vals s (fun τ z => ξ τ (ζ τ z)).
Proof. apply etas_ren. intros; apply eta_ren. Qed.

(** ** Extensionnalité *)

Lemma genv_up_ext V D {Γ Γ'} (ρ ρ' : genv Γ Γ') :
  (forall σ x, ρ σ x = ρ' σ x) -> forall σ x, genv_up V D ρ σ x = genv_up V D ρ' σ x.
Proof. intros H σ x; unfold genv_up; destruct (vsplit D x); [reflexivity|rewrite H; reflexivity]. Qed.

Lemma tr_ext_mut :
  (forall Γ s (t : tm1 Γ s) Γ' (ρ ρ' : genv Γ Γ') (ζ ζ' : ren (A s) Γ'),
      (forall σ x, ρ σ x = ρ' σ x) -> (forall τ z, ζ τ z = ζ' τ z) ->
      tr t Γ' ρ ζ = tr t Γ' ρ' ζ') /\
  (forall Γ Θ (a : Terms.args Sym1 Γ Θ) Γ' (ρ ρ' : genv Γ Γ'),
      (forall σ x, ρ σ x = ρ' σ x) -> tra a Γ' ρ = tra a Γ' ρ').
Proof.
  apply tm_args_ind.
  - intros Γ σ x a IH Γ' ρ ρ' ζ ζ' H Hz. destruct σ as [D c]. rewrite !tr_tvar, H.
    f_equal. apply vcat_ext; [apply vals_ext, Hz|apply IH, H].
  - intros Γ σ c a IH Γ' ρ ρ' ζ ζ' H Hz. rewrite !tr_tsym. f_equal.
    apply vcat_ext; [apply vals_ext, Hz|apply IH, H].
  - reflexivity.
  - intros Γ σ Θ u IHu a IHa Γ' ρ ρ' H. rewrite !tra_acons. f_equal; [|apply IHa, H].
    destruct σ as [D c]. rewrite !trtms_Spec. apply IHu; [apply genv_up_ext, H|reflexivity].
Qed.

Lemma tr_ext {Γ s} (t : tm1 Γ s) Γ' (ρ ρ' : genv Γ Γ') (ζ ζ' : ren (A s) Γ') :
  (forall σ x, ρ σ x = ρ' σ x) -> (forall τ z, ζ τ z = ζ' τ z) -> tr t Γ' ρ ζ = tr t Γ' ρ' ζ'.
Proof. apply tr_ext_mut. Qed.

Lemma tra_ext {Γ Θ} (a : Terms.args Sym1 Γ Θ) Γ' (ρ ρ' : genv Γ Γ') :
  (forall σ x, ρ σ x = ρ' σ x) -> tra a Γ' ρ = tra a Γ' ρ'.
Proof. apply tr_ext_mut. Qed.

Lemma trtms_ext {Γ σ} (u : tms Sym1 Γ σ) Γ' (ρ ρ' : genv Γ Γ') :
  (forall σ x, ρ σ x = ρ' σ x) -> trtms u Γ' ρ = trtms u Γ' ρ'.
Proof.
  intros H; destruct σ as [D c]; rewrite !trtms_Spec.
  apply tr_ext; [apply genv_up_ext, H|reflexivity].
Qed.

(** ** Renommages *)

Lemma tr_ren_mut :
  (forall Γ s (t : tm1 Γ s) Δ (ξ : ren Γ Δ) Γ' (ρ : genv Δ Γ') (ζ : ren (A s) Γ'),
      tr (ren_tm t ξ) Γ' ρ ζ = tr t Γ' (fun σ x => ρ σ (ξ σ x)) ζ) /\
  (forall Γ Θ (a : Terms.args Sym1 Γ Θ) Δ (ξ : ren Γ Δ) Γ' (ρ : genv Δ Γ'),
      tra (ren_args a ξ) Γ' ρ = tra a Γ' (fun σ x => ρ σ (ξ σ x))).
Proof.
  apply tm_args_ind.
  - intros Γ σ x a IH Δ ξ Γ' ρ ζ. destruct σ as [D c].
    rewrite ren_tvar, !tr_tvar. f_equal. f_equal. apply IH.
  - intros Γ σ c a IH Δ ξ Γ' ρ ζ. rewrite ren_tsym, !tr_tsym. f_equal. f_equal. apply IH.
  - reflexivity.
  - intros Γ σ Θ u IHu a IHa Δ ξ Γ' ρ. rewrite ren_args_acons, !tra_acons. f_equal; [|apply IHa].
    destruct σ as [D c]. rewrite !trtms_Spec. cbn [dom]. rewrite IHu.
    apply tr_ext; [|reflexivity]. intros τ x. vcase x; vsimp; reflexivity.
Qed.

Lemma ren_tr_mut :
  (forall Γ s (t : tm1 Γ s) Γ' (ρ : genv Γ Γ') (ζ : ren (A s) Γ') Δ' (ξ : ren Γ' Δ'),
      ren_tm (tr t Γ' ρ ζ) ξ = tr t Δ' (fun σ x => ξ (gspec σ) (ρ σ x)) (fun τ z => ξ τ (ζ τ z))) /\
  (forall Γ Θ (a : Terms.args Sym1 Γ Θ) Γ' (ρ : genv Γ Γ') Δ' (ξ : ren Γ' Δ'),
      ren_args (tra a Γ' ρ) ξ = tra a Δ' (fun σ x => ξ (gspec σ) (ρ σ x))).
Proof.
  apply tm_args_ind.
  - intros Γ σ x a IH Γ' ρ ζ Δ' ξ. destruct σ as [D c]. rewrite !tr_tvar.
    transitivity (@tvar _ Sym2 Δ' (Spec (A c ++ map gspec D) P2) (ξ _ (ρ _ x))
                    (ren_args (vcat (A c) (vals c ζ) (tra a Γ' ρ)) ξ)); [reflexivity|].
    f_equal. rewrite ren_args_vcat, ren_vals, IH. reflexivity.
  - intros Γ σ c a IH Γ' ρ ζ Δ' ξ. rewrite !tr_tsym, ren_vsubst, <- ren_args_vren.
    f_equal. rewrite ren_args_vcat, ren_vals, IH. reflexivity.
  - reflexivity.
  - intros Γ σ Θ u IHu a IHa Γ' ρ Δ' ξ. rewrite !tra_acons.
    etransitivity; [exact (ren_args_acons (trtms u Γ' ρ) (tra a Γ' ρ) ξ)|].
    f_equal; [|apply IHa].
    destruct σ as [D c]. rewrite !trtms_Spec. cbn [dom gspec]. rewrite IHu.
    apply tr_ext.
    + intros τ x. vcase x; vsimp; reflexivity.
    + intros τ z. unfold zeta_up. vsimp. reflexivity.
Qed.

Lemma tr_ren {Γ s} (t : tm1 Γ s) {Δ} (ξ : ren Γ Δ) Γ' (ρ : genv Δ Γ') (ζ : ren (A s) Γ') :
  tr (ren_tm t ξ) Γ' ρ ζ = tr t Γ' (fun σ x => ρ σ (ξ σ x)) ζ.
Proof. apply tr_ren_mut. Qed.

Lemma ren_tr {Γ s} (t : tm1 Γ s) Γ' (ρ : genv Γ Γ') (ζ : ren (A s) Γ') {Δ'} (ξ : ren Γ' Δ') :
  ren_tm (tr t Γ' ρ ζ) ξ = tr t Δ' (fun σ x => ξ (gspec σ) (ρ σ x)) (fun τ z => ξ τ (ζ τ z)).
Proof. apply ren_tr_mut. Qed.

Lemma tra_ren {Γ Θ} (a : Terms.args Sym1 Γ Θ) {Δ} (ξ : ren Γ Δ) Γ' (ρ : genv Δ Γ') :
  tra (ren_args a ξ) Γ' ρ = tra a Γ' (fun σ x => ρ σ (ξ σ x)).
Proof. apply tr_ren_mut. Qed.

Lemma ren_tra {Γ Θ} (a : Terms.args Sym1 Γ Θ) Γ' (ρ : genv Γ Γ') {Δ'} (ξ : ren Γ' Δ') :
  ren_args (tra a Γ' ρ) ξ = tra a Δ' (fun σ x => ξ (gspec σ) (ρ σ x)).
Proof. apply ren_tr_mut. Qed.

Lemma trtms_ren {Γ σ} (u : tms Sym1 Γ σ) {Δ} (ξ : ren Γ Δ) Γ' (ρ : genv Δ Γ') :
  trtms (ren_tms u ξ) Γ' ρ = trtms u Γ' (fun σ x => ρ σ (ξ σ x)).
Proof.
  destruct σ as [D c]. unfold ren_tms. rewrite !trtms_Spec. cbn [dom].
  rewrite tr_ren. apply tr_ext; [|reflexivity]. intros τ x. vcase x; vsimp; reflexivity.
Qed.

Lemma ren_trtms {Γ σ} (u : tms Sym1 Γ σ) Γ' (ρ : genv Γ Γ') {Δ'} (ξ : ren Γ' Δ') :
  ren_tms (trtms u Γ' ρ) ξ = trtms u Δ' (fun σ x => ξ (gspec σ) (ρ σ x)).
Proof.
  destruct σ as [D c]. unfold ren_tms. rewrite !trtms_Spec. cbn [dom gspec].
  rewrite ren_tr. apply tr_ext.
  - intros τ x. vcase x; vsimp; reflexivity.
  - intros τ z. unfold zeta_up. vsimp. reflexivity.
Qed.

Lemma trtms_wk D {Δ σ} (u : tms Sym1 Δ σ) V Δ' (ρ : genv Δ Δ') :
  trtms (ren_tms u (wk D)) ((V ++ map gspec D) ++ Δ') (genv_up V D ρ)
  = ren_tms (trtms u Δ' ρ) (wk (V ++ map gspec D)).
Proof.
  rewrite trtms_ren, ren_trtms. apply trtms_ext; intros τ x. unfold wk. vsimp. reflexivity.
Qed.


(** ** Kits reliés par la traduction *)

Definition gktr (m : nat) {Γ Δ Γ' Δ'} (ρΓ : genv Γ Γ') (ρΔ : genv Δ Δ')
  (K : kit Sym1 Γ Δ) (K' : kit Sym2 Γ' Δ') : Prop :=
  forall σ x,
    match K σ x with
    | inl y => K' (gspec σ) (ρΓ σ x) = inl (ρΔ σ y)
    | inr (u, f) => f = happ σ /\ depth σ < m /\
                    K' (gspec σ) (ρΓ σ x) = inr (trtms u Δ' ρΔ, happ (gspec σ))
    end.

Lemma gktr_kup m V D {Γ Δ Γ' Δ'} (ρΓ : genv Γ Γ') (ρΔ : genv Δ Δ') K K' :
  gktr m ρΓ ρΔ K K' ->
  gktr m (genv_up V D ρΓ) (genv_up V D ρΔ) (kup D K) (kup (V ++ map gspec D) K').
Proof.
  intros H σ x. vcase x; vsimp; [reflexivity|].
  specialize (H σ z). destruct (K σ z) as [w|[u f]]; cbn [eshift]; vsimp.
  - rewrite H; cbn [eshift]. reflexivity.
  - destruct H as (-> & Hd & H). split; [reflexivity|split; [exact Hd|]].
    rewrite H; cbn [eshift]. rewrite trtms_wk. reflexivity.
Qed.

(** Les valeurs d'un corps restent des variables sous un relèvement. *)
Lemma trav_vals_kup c (B : ctx Srt2) {Γ' Δ'} (K' : kit Sym2 Γ' Δ') :
  trav_args (vals c (zeta_up (Γ' := Γ') (A c) B)) (kup (A c ++ B) K')
  = vals c (zeta_up (Γ' := Δ') (A c) B).
Proof.
  unfold vals. apply (etas_trav_inl (A c) (fun τ _ => trav_eta_inl τ)).
  intros τ z. unfold zeta_up. apply kup_vl.
Qed.

(** La commutation avec [happ] jusqu'à la profondeur d. *)
Definition ghapp (d : nat) : Prop :=
  forall D c, depth (Spec D c) < d ->
  forall Δ Δ' (ρ : genv Δ Δ') (ζ : ren (A c) Δ') (u : tm1 (D ++ Δ) c) (b : Terms.args Sym1 Δ D),
    tr (happ (Spec D c) u b) Δ' ρ ζ
    = happ (Spec (A c ++ map gspec D) P2)
        (tr u ((A c ++ map gspec D) ++ Δ') (genv_up (A c) D ρ) (zeta_up (A c) (map gspec D)))
        (vcat (A c) (vals c ζ) (tra b Δ' ρ)).

Lemma tr_trav_mut m (HC : ghapp m) :
  (forall Γ s (t : tm1 Γ s) Δ Γ' Δ' (ρΓ : genv Γ Γ') (ρΔ : genv Δ Δ') (ζ : ren (A s) Γ')
          (ζ' : ren (A s) Δ') K K' n,
      gktr m ρΓ ρΔ K K' -> bounded n K' -> trav_args (vals s ζ) K' = vals s ζ' ->
      tr (trav t K) Δ' ρΔ ζ' = trav (tr t Γ' ρΓ ζ) K') /\
  (forall Γ Θ (a : Terms.args Sym1 Γ Θ) Δ Γ' Δ' (ρΓ : genv Γ Γ') (ρΔ : genv Δ Δ') K K' n,
      gktr m ρΓ ρΔ K K' -> bounded n K' ->
      tra (trav_args a K) Δ' ρΔ = trav_args (tra a Γ' ρΓ) K').
Proof.
  apply tm_args_ind.
  - intros Γ σ x a IH Δ Γ' Δ' ρΓ ρΔ ζ ζ' K K' n HK Hn Hz. destruct σ as [D c].
    cbn [cod] in Hz. pose proof (HK _ x) as Hx.
    assert (E : trav (tr (tvar x a) Γ' ρΓ ζ) K'
                = match K' (gspec (Spec D c)) (ρΓ _ x) with
                  | inl y => @tvar _ Sym2 Δ' (gspec (Spec D c)) y
                               (trav_args (vcat (A c) (vals c ζ) (tra a Γ' ρΓ)) K')
                  | inr (u, f) => f Δ' u (trav_args (vcat (A c) (vals c ζ) (tra a Γ' ρΓ)) K')
                  end) by reflexivity.
    rewrite E, trav_tvar, trav_args_vcat, Hz. clear E.
    destruct (K _ x) as [y|[u f]].
    + rewrite Hx, tr_tvar. f_equal. f_equal. first [apply (IH _ _ _ _ _ _ _ _ HK Hn)|symmetry; apply (IH _ _ _ _ _ _ _ _ HK Hn)].
    + destruct Hx as (-> & Hd & Hx). rewrite Hx.
      rewrite (HC D c Hd). rewrite trtms_Spec. f_equal. f_equal.
      first [apply (IH _ _ _ _ _ _ _ _ HK Hn)|symmetry; apply (IH _ _ _ _ _ _ _ _ HK Hn)].
  - intros Γ σ c a IH Δ Γ' Δ' ρΓ ρΔ ζ ζ' K K' n HK Hn Hz.
    rewrite trav_tsym, !tr_tsym, (trav_vsubst n _ _ K' Hn), trav_args_vcat, Hz.
    f_equal. f_equal. first [apply (IH _ _ _ _ _ _ _ _ HK Hn)|symmetry; apply (IH _ _ _ _ _ _ _ _ HK Hn)].
  - reflexivity.
  - intros Γ σ Θ u IHu a IHa Δ Γ' Δ' ρΓ ρΔ K K' n HK Hn.
    rewrite trav_args_acons, !tra_acons.
    etransitivity; [|symmetry; exact (trav_args_acons (trtms u Γ' ρΓ) (tra a Γ' ρΓ) K')].
    f_equal; [|apply (IHa _ _ _ _ _ _ _ _ HK Hn)].
    destruct σ as [D c]. rewrite !trtms_Spec. cbn [dom gspec].
    apply (IHu _ _ _ _ _ _ _ (kup D K) (kup (A c ++ map gspec D) K') n).
    + apply gktr_kup, HK.
    + apply bounded_kup, Hn.
    + apply trav_vals_kup.
Qed.

(** ** La commutation avec l'application héréditaire *)

Lemma trav_vals_inst c (B : ctx Srt2) {Δ'} (ζ : ren (A c) Δ') (g : args2 Δ' B) :
  trav_args (vals c (zeta_up (Γ' := Δ') (A c) B))
    (inst_kit (A c ++ B) (vcat (A c) (vals c ζ) g) (happs (A c ++ B)))
  = vals c ζ.
Proof.
  apply args_ext; intros τ z. rewrite aget_trav. unfold vals at 1. rewrite aget_etas.
  unfold zeta_up.
  rewrite (trav_eta_inr τ _ (vl Δ' (vl B z)) (aget z (vals c ζ)) (happ τ)).
  - unfold vals; rewrite aget_etas. apply happ_eta_unit.
  - rewrite inst_kit_vl, aget_vcat_l, all_get_happs. reflexivity.
Qed.

Lemma aget_tra {Θ σ} (z : var Θ σ) {Γ} (b : Terms.args Sym1 Γ Θ) Γ' (ρ : genv Γ Γ') :
  aget (vmapg z) (tra b Γ' ρ) = trtms (aget z b) Γ' ρ.
Proof.
  revert b; induction z as [Θ0 σ0|Θ0 σ0 τ0 z IH]; intros b;
    rewrite (args_eta b), tra_acons; cbn [vmapg aget ahd atl]; [reflexivity|apply IH].
Qed.

Theorem tr_happ_all d : ghapp d.
Proof.
  induction d as [|d IHd]; intros D c Hd; [lia|].
  intros Δ Δ' ρ ζ u b. rewrite !happ_Spec.
  assert (HC : ghapp (depth (Spec D c))) by (intros D' c' H'; apply IHd; lia).
  apply (proj1 (tr_trav_mut _ HC) _ _ u Δ ((A c ++ map gspec D) ++ Δ') Δ' (genv_up (A c) D ρ) ρ
                 (zeta_up (A c) (map gspec D)) ζ _ _
                 (depth (Spec (A c ++ map gspec D) P2))).
  - intros σ x. vcase x; vsimp.
    + rewrite !all_get_happs, aget_vcat_r, aget_tra.
      split; [reflexivity|split; [exact (depth_dom c z)|reflexivity]].
    + reflexivity.
  - intros σ' x u' f E. unfold inst_kit in E. destruct (vsplit (A c ++ map gspec D) x) as [z|y];
      [|discriminate].
    injection E as <- <-. split; [apply all_get_happs|exact (depth_dom P2 z)].
  - apply trav_vals_inst.
Qed.

(** ** La commutation avec la substitution par un vecteur *)

Theorem tr_vsubst {Θ Γ s} (t : tm1 Θ s) (v : vec Sym1 Θ Γ) Γ' (ρ : genv Γ Γ') (ζ : ren (A s) Γ')
  Θ' (ρΘ : genv Θ Θ') (ζΘ : ren (A s) Θ') (v' : vec Sym2 Θ' Γ') :
  (forall σ x, aget (ρΘ σ x) v' = trtms (aget x v) Γ' ρ) ->
  (forall τ z, aget (ζΘ τ z) v' = eta τ (ζ τ z)) ->
  tr (vsubst t v) Γ' ρ ζ = vsubst (tr t Θ' ρΘ ζΘ) v'.
Proof.
  intros Hv Hz. unfold vsubst at 1, subst.
  apply (proj1 (tr_trav_mut (S (depths Θ)) (tr_happ_all _)) _ _ t Γ Θ' Γ' ρΘ ρ ζΘ ζ _ _
           (S (depths Θ'))).
  - intros σ x. cbn [sub_kit]. unfold vget, sub_kit. rewrite Hv.
    split; [reflexivity|split; [pose proof (depth_var x); lia|reflexivity]].
  - apply bounded_sub_kit.
  - apply args_ext; intros τ z. rewrite aget_trav. unfold vals; rewrite !aget_etas.
    rewrite (trav_eta_inr τ _ (ζΘ τ z) (aget (ζΘ τ z) v') (happ τ)).
    + rewrite Hz. apply happ_eta_unit.
    + reflexivity.
Qed.


(** ** La logique de L2 *)

Context {II : @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) imp_idx (l_rules Sym2 L2) (@imp_rules Srt2 Sym2 P2 HI)}.
Context {IA : @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) and_idx (l_rules Sym2 L2) (@and_rules Srt2 Sym2 P2 HA)}.
Context (Iall : forall a (q : Q2 a),
           @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) all_idx (l_rules Sym2 L2) (@all_rules Srt2 Sym2 P2 a (qall a q))).
Context (Iex : forall a (q : Q2 a),
           @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) ex_idx (l_rules Sym2 L2) (@ex_rules Srt2 Sym2 P2 a (qex a q))).

Lemma p_ax {Δ} (Ξ : list (form2 Δ)) φ : In φ Ξ -> prov2 Ξ φ.
Proof. apply d_ax. Qed.

Lemma p_eq {Δ} (Ξ : list (form2 Δ)) φ ψ : φ = ψ -> prov2 Ξ φ -> prov2 Ξ ψ.
Proof. intros <-; exact (fun H => H). Qed.

Lemma p_weaken {Δ} (Ξ Ξ' : list (form2 Δ)) φ : prov2 Ξ φ -> incl Ξ Ξ' -> prov2 Ξ' φ.
Proof. intros H Hi; exact (deriv_weaken _ _ _ H Ξ' Hi). Qed.

Lemma p_cut {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ φ -> prov2 (φ :: Ξ) ψ -> prov2 Ξ ψ.
Proof. apply deriv_cut. Qed.

Lemma p_impI {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 (φ :: Ξ) ψ -> prov2 Ξ (Imp φ ψ).
Proof. apply (@imp_I _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HI II). Qed.

Lemma p_impE {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (Imp φ ψ) -> prov2 Ξ φ -> prov2 Ξ ψ.
Proof. apply (@imp_E _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HI II). Qed.

Lemma p_andI {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ φ -> prov2 Ξ ψ -> prov2 Ξ (And φ ψ).
Proof. apply (@and_I _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HA IA). Qed.

Lemma p_andE1 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (And φ ψ) -> prov2 Ξ φ.
Proof. apply (@and_E1 _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HA IA). Qed.

Lemma p_andE2 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (And φ ψ) -> prov2 Ξ ψ.
Proof. apply (@and_E2 _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HA IA). Qed.

Lemma p_iff1 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (Iff φ ψ) -> prov2 Ξ φ -> prov2 Ξ ψ.
Proof. intros H1 H2; exact (p_impE _ _ _ (p_andE1 _ _ _ H1) H2). Qed.

Lemma p_iff2 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (Iff φ ψ) -> prov2 Ξ ψ -> prov2 Ξ φ.
Proof. intros H1 H2; exact (p_impE _ _ _ (p_andE2 _ _ _ H1) H2). Qed.

Lemma p_allI (k : qsort) {Δ} (Ξ : list (form2 Δ)) (φ : form2 (ι (projT1 k) :: Δ)) :
  prov2 (wk_list [ι (projT1 k)] Ξ) φ -> prov2 Ξ (All1 k φ).
Proof. apply (@all_I _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) _ _ (Iall _ (projT2 k))). Qed.

Lemma p_exI (k : qsort) {Δ} (Ξ : list (form2 Δ)) (φ : form2 (ι (projT1 k) :: Δ)) (t : tm2 Δ (projT1 k)) :
  prov2 Ξ (vsubst φ (Arrow.inst1 t)) -> prov2 Ξ (Ex1 k φ).
Proof. apply (@ex_I _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) _ _ (Iex _ (projT2 k))). Qed.

(** ** Renommage des formules *)

Lemma upr_cons (τ : spec Srt2) (Λ : ctx Srt2) {Γ Δ} (ξ : ren Γ Δ) σ (x : var (τ :: (Λ ++ Γ)) σ) :
  upr (τ :: Λ) ξ σ x = upr [τ] (upr Λ ξ) σ x.
Proof.
  revert σ x. refine (var_inv _ _ _); [reflexivity|].
  intros σ y. unfold upr; simpl. destruct (vsplit Λ y); reflexivity.
Qed.

Lemma ren_Bin (c : Sym2 (Spec [ι P2; ι P2] P2)) {Γ Δ} (φ ψ : form2 Γ) (ξ : ren Γ Δ) :
  ren_tm (Bin c φ ψ) ξ = Bin c (ren_tm φ ξ) (ren_tm ψ ξ).
Proof. unfold Bin; cbn. repeat f_equal; apply ren_ext; reflexivity. Qed.

Lemma ren_And {Γ Δ} (φ ψ : form2 Γ) (ξ : ren Γ Δ) :
  ren_tm (And φ ψ) ξ = And (ren_tm φ ξ) (ren_tm ψ ξ).
Proof. apply ren_Bin. Qed.

Lemma ren_Imp {Γ Δ} (φ ψ : form2 Γ) (ξ : ren Γ Δ) :
  ren_tm (Imp φ ψ) ξ = Imp (ren_tm φ ξ) (ren_tm ψ ξ).
Proof. apply ren_Bin. Qed.

Lemma ren_Iff {Γ Δ} (φ ψ : form2 Γ) (ξ : ren Γ Δ) :
  ren_tm (Iff φ ψ) ξ = Iff (ren_tm φ ξ) (ren_tm ψ ξ).
Proof. unfold Iff; rewrite ren_And, !ren_Imp; reflexivity. Qed.

Lemma ren_All1 k {Γ Δ} (φ : form2 (ι (projT1 k) :: Γ)) (ξ : ren Γ Δ) :
  ren_tm (All1 k φ) ξ = All1 k (ren_tm φ (upr [ι (projT1 k)] ξ)).
Proof. reflexivity. Qed.

Lemma ren_Ex1 k {Γ Δ} (φ : form2 (ι (projT1 k) :: Γ)) (ξ : ren Γ Δ) :
  ren_tm (Ex1 k φ) ξ = Ex1 k (ren_tm φ (upr [ι (projT1 k)] ξ)).
Proof. reflexivity. Qed.

Lemma ren_Alls K {Γ Δ} (φ : form2 (blk K ++ Γ)) (ξ : ren Γ Δ) :
  ren_tm (Alls K φ) ξ = Alls K (ren_tm φ (upr (blk K) ξ)).
Proof.
  revert Γ Δ φ ξ; induction K as [|k K IH]; intros Γ Δ φ ξ; cbn [Alls blk map].
  - apply ren_ext; reflexivity.
  - rewrite IH, ren_All1. f_equal. f_equal. apply ren_ext; intros σ x. symmetry; apply upr_cons.
Qed.

Lemma ren_Exs K {Γ Δ} (φ : form2 (blk K ++ Γ)) (ξ : ren Γ Δ) :
  ren_tm (Exs K φ) ξ = Exs K (ren_tm φ (upr (blk K) ξ)).
Proof.
  revert Γ Δ φ ξ; induction K as [|k K IH]; intros Γ Δ φ ξ; cbn [Exs blk map].
  - apply ren_ext; reflexivity.
  - rewrite IH, ren_Ex1. f_equal. f_equal. apply ren_ext; intros σ x. symmetry; apply upr_cons.
Qed.

Lemma ren_Evv {Δ} s (x y : ren (A s) Δ) {Δ'} (ξ : ren Δ Δ') :
  ren_tm (Evv s x y) ξ = Evv s (fun τ z => ξ τ (x τ z)) (fun τ z => ξ τ (y τ z)).
Proof.
  unfold Evv. rewrite ren_vsubst, <- ren_args_vren, ren_args_vcat, !ren_vals. reflexivity.
Qed.

Lemma Evv_ext {Δ} s (x x' y y' : ren (A s) Δ) :
  (forall τ z, x τ z = x' τ z) -> (forall τ z, y τ z = y' τ z) -> Evv s x y = Evv s x' y'.
Proof. intros H1 H2; unfold Evv; rewrite (vals_ext s x x' H1), (vals_ext s y y' H2); reflexivity. Qed.

(** ** Monotonie de la prouvabilité dans les mondes *)

Lemma ext_refl {Δ} (Ξ : list (form2 Δ)) : ext Ξ rid Ξ.
Proof. intros φ Hφ. apply in_map_iff in Hφ as [ψ [<- Hψ]]. rewrite ren_id. exact Hψ. Qed.

Lemma ext_app {Δ} (Ξ Ξ0 : list (form2 Δ)) : ext Ξ rid (Ξ ++ Ξ0).
Proof. intros φ Hφ. apply in_or_app; left. exact (ext_refl Ξ φ Hφ). Qed.

Lemma ext_trans {Δ} (Ξ : list (form2 Δ)) {Δ'} (ρ : ren Δ Δ') Ξ' {Δ''} (ρ' : ren Δ' Δ'') Ξ'' :
  ext Ξ ρ Ξ' -> ext Ξ' ρ' Ξ'' -> ext Ξ (fun σ x => ρ' σ (ρ σ x)) Ξ''.
Proof.
  intros H1 H2 φ Hφ. apply in_map_iff in Hφ as [ψ [<- Hψ]].
  replace (ren_tm ψ (fun σ x => ρ' σ (ρ σ x))) with (ren_tm (ren_tm ψ ρ) ρ')
    by (rewrite ren_ren; reflexivity).
  apply H2. apply in_map_iff. exists (ren_tm ψ ρ). split; [reflexivity|].
  apply H1. apply in_map_iff. exists ψ. split; [reflexivity|exact Hψ].
Qed.

Lemma p_ren {Δ} (Ξ : list (form2 Δ)) φ {Δ'} (ρ : ren Δ Δ') Ξ' :
  prov2 Ξ φ -> ext Ξ ρ Ξ' -> prov2 Ξ' (ren_tm φ ρ).
Proof.
  intros H Hx. pose proof (@deriv_subst _ _ _ _ _ _ _ _ _ H Δ' (vpre ρ (vid Δ'))) as H'.
  rewrite <- ren_as_vsubst in H'. eapply p_weaken; [exact H'|].
  intros ψ Hψ. unfold vsubst_list in Hψ. apply in_map_iff in Hψ as [χ [<- Hχ]].
  rewrite <- ren_as_vsubst. apply Hx. exact (in_map (fun ψ => ren_tm ψ ρ) Ξ χ Hχ).
Qed.

(** ** Introductions itérées *)

Lemma p_AllsI K {Δ} (Ξ : list (form2 Δ)) (φ : form2 (blk K ++ Δ)) :
  prov2 (map (fun ψ => ren_tm ψ (wk (blk K))) Ξ) φ -> prov2 Ξ (Alls K φ).
Proof.
  revert Δ Ξ φ; induction K as [|k K IH]; intros Δ Ξ φ H; cbn [Alls blk map] in *.
  - eapply p_weaken; [exact H|]. intros ψ Hψ. apply in_map_iff in Hψ as [χ [<- Hχ]].
    replace (ren_tm χ (wk [])) with χ; [exact Hχ|]. symmetry. etransitivity; [|apply ren_id].
    apply ren_ext; reflexivity.
  - apply IH, p_allI. eapply p_weaken; [exact H|].
    intros ψ Hψ. unfold wk_list. apply in_map_iff in Hψ as [χ [<- Hχ]].
    apply in_map_iff. exists (ren_tm χ (wk (blk K))).
    split; [|exact (in_map (fun ψ => ren_tm ψ (wk (blk K))) Ξ χ Hχ)].
    rewrite ren_ren. apply ren_ext; reflexivity.
Qed.

(** Le renommage qui envoie le bloc sur des variables ξ. *)
Definition catr {K : list qsort} {Δ} (ξ : ren (blk K) Δ) : ren (blk K ++ Δ) Δ :=
  fun τ x => match vsplit (blk K) x with inl z => ξ τ z | inr y => y end.

Lemma catr_cons k K {Δ} (ξ : ren (blk (k :: K)) Δ) σ (y : var (blk K ++ Δ) σ) :
  catr (K := k :: K) ξ σ (vs y) = catr (K := K) (fun τ z => ξ τ (vs z)) σ y.
Proof. unfold catr; simpl. destruct (vsplit (blk K) y); reflexivity. Qed.

Lemma p_ExsI K {Δ} (Ξ : list (form2 Δ)) (φ : form2 (blk K ++ Δ)) (ξ : ren (blk K) Δ) :
  prov2 Ξ (ren_tm φ (catr ξ)) -> prov2 Ξ (Exs K φ).
Proof.
  revert Δ Ξ φ ξ; induction K as [|k K IH]; intros Δ Ξ φ ξ H; cbn [Exs blk map] in *.
  - eapply p_eq; [|exact H]. etransitivity; [|apply ren_id]. apply ren_ext; reflexivity.
  - apply (IH _ _ _ (fun τ z => ξ τ (vs z))). rewrite ren_Ex1.
    apply (p_exI k _ _ (@tvar _ Sym2 Δ (ι (projT1 k)) (ξ _ vz) anil)).
    eapply p_eq; [|exact H].
    rewrite ren_as_vsubst, !vsubst_ren. f_equal.
    apply vec_ext; intros σ x. unfold vget. rewrite !aget_vpre, aget_vid.
    revert σ x. refine (var_inv _ _ _); [reflexivity|].
    intros σ y. rewrite catr_cons. unfold Arrow.inst1. cbn. rewrite ?aget_vid. reflexivity.
Qed.

(** ** Vecteurs de graphes indexés par les variables de L1 *)

Fixpoint gvec (Θ : ctx Srt1) {Δ} : (forall σ, var Θ σ -> tms Sym2 Δ (gspec σ)) -> args2 Δ (map gspec Θ) :=
  match Θ return (forall σ, var Θ σ -> tms Sym2 Δ (gspec σ)) -> args2 Δ (map gspec Θ) with
  | [] => fun _ => anil
  | σ :: Θ' => fun f => @acons _ Sym2 Δ (gspec σ) (map gspec Θ') (f σ vz) (gvec Θ' (fun τ y => f τ (vs y)))
  end.

Lemma aget_gvec {Θ σ} (x : var Θ σ) {Δ} (f : forall σ, var Θ σ -> tms Sym2 Δ (gspec σ)) :
  aget (vmapg x) (gvec Θ f) = f σ x.
Proof.
  revert Δ f; induction x as [Θ0 σ0|Θ0 σ0 τ0 x IH]; intros Δ f; [reflexivity|].
  apply (IH _ (fun τ y => f τ (vs y))).
Qed.

Lemma vmapg_ext {Θ Δ} (a b : args2 Δ (map gspec Θ)) :
  (forall σ (x : var Θ σ), aget (vmapg x) a = aget (vmapg x) b) -> a = b.
Proof.
  revert a b; induction Θ as [|σ Θ IH]; intros a b H; cbn [map] in *.
  - rewrite (args_nil a), (args_nil b); reflexivity.
  - rewrite (args_eta a), (args_eta b). f_equal.
    + exact (H σ vz).
    + apply IH; intros τ x. exact (H τ (vs x)).
Qed.

Lemma aget_vren {Γ Δ Ξ σ} (x : var Γ σ) (v : vec Sym2 Γ Δ) (ξ : ren Δ Ξ) :
  aget x (vren v ξ) = ren_tms (aget x v) ξ.
Proof. unfold vren. rewrite aget_vmap. reflexivity. Qed.

Lemma vsubst_args_vcomp {Γ Θ} (a : args2 Γ Θ) {Δ} (w : vec Sym2 Γ Δ) : vsubst_args a w = vcomp a w.
Proof. apply args_ext; intros σ z. unfold vsubst_args. rewrite aget_subst_args, aget_vcomp. reflexivity. Qed.

Lemma vsubst_tms_ren {Γ σ} (u : tms Sym2 Γ σ) {Δ Ξ} (ξ : ren Γ Δ) (w : vec Sym2 Δ Ξ) :
  vsubst_tms (ren_tms u ξ) w = vsubst_tms u (vpre ξ w).
Proof.
  unfold vsubst_tms. rewrite subst_tms_ren. apply subst_tms_ext; intros σ' x.
  unfold rs_comp, vget. rewrite aget_vpre. reflexivity.
Qed.

Lemma vsubst_tvar {Γ B b} (x : var Γ (Spec B b)) (a : args2 Γ B) {Δ} (w : vec Sym2 Γ Δ) :
  vsubst (@tvar _ Sym2 Γ (Spec B b) x a) w = happ (Spec B b) (aget x w) (vsubst_args a w).
Proof. reflexivity. Qed.

(** ** La traduction d'une variable η-expansée *)

Lemma tra_etas D :
  (forall σ, var D σ -> forall Γ G (ρ : genv Γ G) (x : var Γ σ),
       trtms (eta σ x) G ρ = eta (gspec σ) (ρ σ x)) ->
  forall Γ G (ρ : genv Γ G) (f : forall σ, var D σ -> var Γ σ)
         (h : forall τ, var (map gspec D) τ -> var G τ),
    (forall σ (z : var D σ), h (gspec σ) (vmapg z) = ρ σ (f σ z)) ->
    tra (etas D f) G ρ = etas (map gspec D) h.
Proof.
  induction D as [|σ D IH]; intros HE Γ G ρ f h Hh; [reflexivity|].
  cbn [etas map]. rewrite tra_acons. f_equal.
  - rewrite (HE σ vz). f_equal. symmetry. exact (Hh σ vz).
  - apply (IH (fun σ' z => HE σ' (vs z))). intros σ' z. exact (Hh σ' (vs z)).
Qed.

Theorem trtms_eta (σ : spec Srt1) :
  forall Γ G (ρ : genv Γ G) (x : var Γ σ), trtms (eta σ x) G ρ = eta (gspec σ) (ρ σ x).
Proof.
  induction σ as [D c IH] using spec_rect'; intros Γ G ρ x.
  rewrite eta_Spec, trtms_Spec, tr_tvar. cbn [gspec]. rewrite eta_Spec, genv_up_vr. f_equal.
  cbn [dom cod].
  assert (E : tra (etas D (fun σ z => vl Γ z)) ((A c ++ map gspec D) ++ G) (genv_up (A c) D ρ)
              = etas (map gspec D) (fun τ y => vl G (vr (A c) y))).
  { apply (tra_etas D IH). intros σ z. rewrite genv_up_vl. reflexivity. }
  rewrite E.
  apply args_ext; intros τ z. vcase z.
  - rewrite aget_vcat_l. unfold vals. rewrite !aget_etas. reflexivity.
  - rewrite aget_vcat_r, !aget_etas. reflexivity.
Qed.

(** ** Forme canonique : la traduction ne dépend que des graphes atteints *)

Lemma tr_canon {Γ s} (t : tm1 Γ s) G (ρ : genv Γ G) (ζ : ren (A s) G) :
  tr t G ρ ζ = vsubst (tr t (A s ++ map gspec Γ) (fun σ x => vr (A s) (vmapg x)) (fun τ z => vl _ z))
                      (vcat (A s) (vals s ζ) (tra (vid Γ) G ρ)).
Proof.
  transitivity (tr (vsubst t (vid Γ)) G ρ ζ); [rewrite vsubst_vid; reflexivity|]. apply tr_vsubst.
  - intros σ x. rewrite aget_vcat_r, aget_tra. reflexivity.
  - intros τ z. rewrite aget_vcat_l. unfold vals. rewrite aget_etas. reflexivity.
Qed.

Lemma tra_vid_pull {Γ} G (ρ : genv Γ G) {Δ} (g : vec Sym2 G Δ) σ (x : var Γ σ) :
  aget (vmapg x) (vcomp (tra (vid Γ) G ρ) g) = aget (ρ σ x) g.
Proof. rewrite aget_vcomp, aget_tra, aget_vid, trtms_eta, vsubst_eta. reflexivity. Qed.

Theorem tr_canon_eq {Γ s} (t : tm1 Γ s) G1 (ρ1 : genv Γ G1) (ζ1 : ren (A s) G1) {Δ}
  (V1 : vec Sym2 G1 Δ) G2 (ρ2 : genv Γ G2) (ζ2 : ren (A s) G2) (V2 : vec Sym2 G2 Δ) :
  (forall σ x, aget (ρ1 σ x) V1 = aget (ρ2 σ x) V2) ->
  (forall τ z, aget (ζ1 τ z) V1 = aget (ζ2 τ z) V2) ->
  vsubst (tr t G1 ρ1 ζ1) V1 = vsubst (tr t G2 ρ2 ζ2) V2.
Proof.
  intros H1 H2. rewrite (tr_canon t G1), (tr_canon t G2), !vsubst_vsubst. f_equal.
  rewrite !vcomp_vcat. apply vcat_ext.
  - apply args_ext; intros τ z. rewrite !vsubst_args_vcomp, !aget_vcomp. unfold vals.
    rewrite !aget_etas, !vsubst_eta. apply H2.
  - apply vmapg_ext; intros σ x. rewrite !tra_vid_pull. apply H1.
Qed.

Lemma trtms_canon_eq {Γ σ} (u : tms Sym1 Γ σ) G1 (ρ1 : genv Γ G1) {Δ} (V1 : vec Sym2 G1 Δ)
  G2 (ρ2 : genv Γ G2) (V2 : vec Sym2 G2 Δ) :
  (forall σ x, aget (ρ1 σ x) V1 = aget (ρ2 σ x) V2) ->
  vsubst_tms (trtms u G1 ρ1) V1 = vsubst_tms (trtms u G2 ρ2) V2.
Proof.
  intros H. destruct σ as [D c]. rewrite !vsubst_tms_vup, !trtms_Spec. cbn [dom gspec].
  apply tr_canon_eq.
  - intros σ x. vcase x; vsimp; unfold vup.
    + rewrite !aget_vcat_l, !aget_etas. reflexivity.
    + rewrite !aget_vcat_r, !aget_vren, H. reflexivity.
  - intros τ z. unfold zeta_up, vup. rewrite !aget_vcat_l, !aget_etas. reflexivity.
Qed.

(** ** Les formules *)

Lemma ltrv_canon {Γ} (φ : form1 Γ) G1 (ρ1 : genv Γ G1) {Δ} (V1 : vec Sym2 G1 Δ)
  G2 (ρ2 : genv Γ G2) (V2 : vec Sym2 G2 Δ) :
  (forall σ x, aget (ρ1 σ x) V1 = aget (ρ2 σ x) V2) -> ltrv φ ρ1 V1 = ltrv φ ρ2 V2.
Proof. intros H. unfold ltrv, ltr. apply tr_canon_eq; [exact H|intros τ z; destruct (tl_P T τ z)]. Qed.

Lemma ltrv_ren {Γ} (φ : form1 Γ) {Γ1} (ξ : ren Γ Γ1) G (ρ : genv Γ1 G) {Δ} (V : vec Sym2 G Δ) :
  ltrv (ren_tm φ ξ) ρ V = ltrv φ (fun σ x => ρ σ (ξ σ x)) V.
Proof. unfold ltrv, ltr. rewrite tr_ren. reflexivity. Qed.

Lemma ren_ltrv {Γ} (φ : form1 Γ) G (ρ : genv Γ G) {Δ} (V : vec Sym2 G Δ) {Δ1} (ξ : ren Δ Δ1) :
  ren_tm (ltrv φ ρ V) ξ = ltrv φ ρ (vren V ξ).
Proof. unfold ltrv. apply ren_vsubst. Qed.

(** Une formule traduite comme terme de sorte P1 : son bloc de valeurs est vide. *)
Lemma trv_P {Γ} (φ : form1 Γ) G (ρ : genv Γ G) {Δ} (v : vec Sym2 G Δ) :
  trv φ ρ v = ren_tm (ltrv φ ρ v) (wk (A P1)).
Proof.
  unfold trv, ltrv, ltr. rewrite ren_vsubst. apply tr_canon_eq.
  - intros σ x. rewrite aget_vcat_r. reflexivity.
  - intros τ z. destruct (tl_P T τ z).
Qed.

(** La substitution d'une formule. *)
Lemma ltrv_vsubst {Θ Γ} (φ : form1 Θ) (v : vec Sym1 Θ Γ) G (ρ : genv Γ G) {Δ} (g : vec Sym2 G Δ)
  (w : args2 Δ (map gspec Θ)) :
  (forall σ (x : var Θ σ), aget (vmapg x) w = vsubst_tms (trtms (aget x v) G ρ) g) ->
  ltrv (vsubst φ v) ρ g = ltrv φ (gid Θ) w.
Proof.
  intros H. unfold ltrv, ltr.
  rewrite (tr_vsubst φ v G ρ _ (map gspec Θ) (gid Θ) (fun σ z => False_rect _ (tl_P T σ z)) (tra v G ρ)).
  - rewrite vsubst_vsubst. f_equal. apply vmapg_ext; intros σ x. rewrite aget_vcomp, aget_tra, H. reflexivity.
  - intros σ x. apply aget_tra.
  - intros τ z. destruct (tl_P T τ z).
Qed.

(** ** Les termes : variables, symboles, arguments *)

(** Les graphes des arguments, substitués. *)
Definition trvec {Γ Θ} (a : Terms.args Sym1 Γ Θ) {Δ} (g : args2 Δ (map gspec Γ)) : args2 Δ (map gspec Θ) :=
  vcomp (tra a (map gspec Γ) (gid Γ)) g.

Lemma aget_trvec {Γ Θ σ} (x : var Θ σ) (a : Terms.args Sym1 Γ Θ) {Δ} (g : args2 Δ (map gspec Γ)) :
  aget (vmapg x) (trvec a g) = vsubst_tms (trtms (aget x a) (map gspec Γ) (gid Γ)) g.
Proof. unfold trvec. rewrite aget_vcomp, aget_tra. reflexivity. Qed.

Lemma vals_tra_vsubst c {Γ Θ} (a : Terms.args Sym1 Γ Θ) G (ρ : genv Γ G) {Δ} (g : vec Sym2 G Δ) :
  vcomp (vcat (A c) (vals c (fun τ z => vl G z)) (tra a (A c ++ G) (fun σ x => vr (A c) (ρ σ x))))
        (vcat (A c) (vals c (fun τ z => vl Δ z)) (vren g (wk (A c))))
  = vcat (A c) (vals c (fun τ z => vl Δ z)) (vren (vcomp (tra a G ρ) g) (wk (A c))).
Proof.
  rewrite vcomp_vcat. apply vcat_ext.
  - apply args_ext; intros τ z. rewrite vsubst_args_vcomp, aget_vcomp. unfold vals. rewrite !aget_etas.
    rewrite vsubst_eta, aget_vcat_l, aget_etas. reflexivity.
  - rewrite vren_vcomp. apply args_ext; intros τ y. rewrite !aget_vcomp.
    transitivity (vsubst_tms (ren_tms (aget y (tra a G ρ)) (wk (A c)))
                    (vcat (A c) (vals c (fun τ z => vl Δ z)) (vren g (wk (A c))))).
    + f_equal. rewrite <- aget_ren, ren_tra. reflexivity.
    + rewrite vsubst_tms_ren. f_equal. apply vec_ext; intros σ' x. unfold vget.
      rewrite aget_vpre. unfold wk. rewrite aget_vcat_r. reflexivity.
Qed.

Lemma trv_tvar {Γ D c} (x : var Γ (Spec D c)) (a : Terms.args Sym1 Γ D) {Δ} (g : args2 Δ (map gspec Γ)) :
  trv (tvar x a) (gid Γ) g = gapp (D:=D) (s:=c) (aget (vmapg x) g) rid (trvec a g).
Proof.
  unfold trv. rewrite tr_tvar. cbn [cod dom]. rewrite (vsubst_tvar (B := A c ++ map gspec D) (b := P2)), vsubst_args_vcomp.
  rewrite (vals_tra_vsubst c a (map gspec Γ) (gid Γ) g).
  rewrite aget_vcat_r, aget_vren, happ_vsubst. unfold gapp, ren_tms. cbn [dom gspec].
  rewrite !vsubst_ren. f_equal. apply vec_ext; intros σ y. unfold vget. rewrite !aget_vpre.
  vcase y; vsimp.
  - rewrite !aget_vcat_l. reflexivity.
  - unfold wk. rewrite !aget_vcat_r, aget_vid, aget_etas. reflexivity.
Qed.

Lemma trv_tsym {Γ σ} (f : Sym1 σ) (a : Terms.args Sym1 Γ (dom σ)) {Δ} (g : args2 Δ (map gspec Γ)) :
  trv (tsym f a) (gid Γ) g = gab_inst f (trvec a g).
Proof. unfold trv, gab_inst. rewrite tr_tsym, vsubst_vsubst. f_equal. apply vals_tra_vsubst. Qed.

Lemma ltrv_gid {Γ} (φ : form1 Γ) G (ρ : genv Γ G) {Δ} (V : vec Sym2 G Δ) (w : args2 Δ (map gspec Γ)) :
  (forall σ (x : var Γ σ), aget (vmapg x) w = aget (ρ σ x) V) -> ltrv φ ρ V = ltrv φ (gid Γ) w.
Proof. intros H; apply ltrv_canon; intros σ x; symmetry; apply H. Qed.

(** Un graphe d'argument traduit, appliqué : la traduction du corps, les
    variables liées recevant les graphes appliqués. *)
Lemma gapp_trtms {Γ D c} (u : tms Sym1 Γ (Spec D c)) {Δ} (g : args2 Δ (map gspec Γ)) {Δ'} (ρ : ren Δ Δ')
  (h : args2 Δ' (map gspec D)) (k : args2 Δ' (map gspec (D ++ Γ))) :
  (forall σ (z : var D σ), aget (vmapg (vl Γ z)) k = aget (vmapg z) h) ->
  (forall σ (y : var Γ σ), aget (vmapg (vr D y)) k = ren_tms (aget (vmapg y) g) ρ) ->
  gapp (D:=D) (s:=c) (vsubst_tms (trtms u (map gspec Γ) (gid Γ)) g) ρ h = trv u (gid (D ++ Γ)) k.
Proof.
  intros Hl Hr. unfold gapp, trv. rewrite vsubst_tms_vup, trtms_Spec. cbn [dom gspec].
  rewrite ren_vsubst, vsubst_vsubst. apply tr_canon_eq.
  - intros σ x. rewrite aget_vcat_r, aget_vren, aget_vcomp, aget_vren. vcase x; vsimp; unfold vup.
    + rewrite aget_vcat_l, aget_etas, eta_ren, upr_vl, vsubst_eta, aget_vcat_l, aget_vcat_r, aget_vren, Hl.
      reflexivity.
    + rewrite aget_vcat_r, aget_vren, ren_tms_ren, vsubst_tms_ren. unfold gid. rewrite Hr, ren_tms_ren. cbn [cod].
      rewrite <- (vsubst_tms_vid (ren_tms (aget (vmapg z) g) (rcomp ρ (wk (A c))))), vsubst_tms_ren.
      f_equal. apply vec_ext; intros τ y. unfold vget. rewrite !aget_vpre. unfold rcomp, wk.
      rewrite upr_vr, aget_vcat_r, aget_etas, aget_vid. reflexivity.
  - intros τ z. unfold zeta_up. rewrite aget_vcomp, aget_vren. unfold vup.
    rewrite aget_vcat_l, aget_etas, eta_ren, upr_vl, vsubst_eta, !aget_vcat_l. reflexivity.
Qed.

(** ** La relation logique : monotonie et accès *)

Lemma gapp_ren {Δ D s} (R : tm2 ((A s ++ map gspec D) ++ Δ) P2) {Δ1} (ξ : ren Δ Δ1) {Δ2} (ξ' : ren Δ1 Δ2) h :
  gapp (D:=D) (s:=s) (ren_tm R (upr (A s ++ map gspec D) ξ)) ξ' h
  = gapp (D:=D) (s:=s) R (fun σ x => ξ' σ (ξ σ x)) h.
Proof. unfold gapp. f_equal. rewrite ren_ren. apply ren_ext; intros σ x. apply upr_comp. Qed.

Lemma RelG_mono σ {Δ} (Ξ : list (form2 Δ)) R R' {Δ1} (ξ : ren Δ Δ1) Ξ1 :
  RelG σ Δ Ξ R R' -> ext Ξ ξ Ξ1 -> RelG σ Δ1 Ξ1 (ren_tms R ξ) (ren_tms R' ξ).
Proof.
  destruct σ as [D c]. cbn [RelG]. intros H Hx Δ2 ξ' Ξ2 Hx' g g' Hg.
  unfold ren_tms. cbn [dom gspec]. rewrite !gapp_ren. apply H; [eapply ext_trans; eassumption|exact Hg].
Qed.

Lemma RelA_fix D {Δ} (Ξ : list (form2 Δ)) g g' :
  (fix RelA (D0 : list (spec Srt1)) : args2 Δ (map gspec D0) -> args2 Δ (map gspec D0) -> Prop :=
     match D0 return args2 Δ (map gspec D0) -> args2 Δ (map gspec D0) -> Prop with
     | [] => fun _ _ => True
     | δ :: D1 => fun a a' => RelG δ Δ Ξ (ahd a) (ahd a') /\ RelA D1 (atl a) (atl a')
     end) D g g' <-> RelA D Ξ g g'.
Proof.
  revert g g'; induction D as [|δ D IH]; intros g g'; [cbn; tauto|].
  specialize (IH (atl g) (atl g')). cbn [RelA]. split; intros [H1 H2]; split; try exact H1; apply IH; exact H2.
Qed.

Lemma RelA_get D {Δ} (Ξ : list (form2 Δ)) g g' σ (x : var D σ) :
  RelA D Ξ g g' -> RelG σ Δ Ξ (aget (vmapg x) g) (aget (vmapg x) g').
Proof.
  revert g g'; induction x as [D0 σ0|D0 σ0 τ0 x IH]; intros g g' H.
  - exact (proj1 H).
  - exact (IH _ _ (proj2 H)).
Qed.

Lemma RelA_gvec D {Δ} (Ξ : list (form2 Δ)) (f f' : forall σ, var D σ -> tms Sym2 Δ (gspec σ)) :
  (forall σ x, RelG σ Δ Ξ (f σ x) (f' σ x)) -> RelA D Ξ (gvec D f) (gvec D f').
Proof.
  revert f f'; induction D as [|δ D IH]; intros f f' H; [exact I|].
  split; [exact (H δ vz)|apply IH; intros σ x; exact (H σ (vs x))].
Qed.

Lemma RelA_mono D {Δ} (Ξ : list (form2 Δ)) g g' {Δ1} (ξ : ren Δ Δ1) Ξ1 :
  RelA D Ξ g g' -> ext Ξ ξ Ξ1 -> RelA D Ξ1 (ren_args g ξ) (ren_args g' ξ).
Proof.
  revert g g'; induction D as [|δ D IH]; intros g g' H Hx; [exact I|].
  destruct H as [H1 H2].
  change (RelG δ Δ1 Ξ1 (ahd (ren_args (Θ := gspec δ :: map gspec D) g ξ))
                       (ahd (ren_args (Θ := gspec δ :: map gspec D) g' ξ)) /\
          RelA D Ξ1 (atl (ren_args (Θ := gspec δ :: map gspec D) g ξ))
                    (atl (ren_args (Θ := gspec δ :: map gspec D) g' ξ))).
  rewrite (args_eta (σ := gspec δ) (Θ := map gspec D) g), (args_eta (σ := gspec δ) (Θ := map gspec D) g'),
    !ren_args_acons.
  split; [exact (RelG_mono _ _ _ _ _ _ H1 Hx)|exact (IH _ _ H2 Hx)].
Qed.

Lemma ext_incl {Δ} (Ξ Ξ' : list (form2 Δ)) : incl Ξ Ξ' -> ext Ξ rid Ξ'.
Proof. intros H φ Hφ. apply in_map_iff in Hφ as [ψ [<- Hψ]]. rewrite ren_id. apply H, Hψ. Qed.

Lemma RelA_incl D {Δ} (Ξ Ξ' : list (form2 Δ)) g g' : RelA D Ξ g g' -> incl Ξ Ξ' -> RelA D Ξ' g g'.
Proof.
  intros H Hi. pose proof (RelA_mono D Ξ g g' rid Ξ' H (ext_incl _ _ Hi)) as H'.
  rewrite !ren_args_id in H'. exact H'.
Qed.

Lemma RelG_incl σ {Δ} (Ξ Ξ' : list (form2 Δ)) R R' : RelG σ Δ Ξ R R' -> incl Ξ Ξ' -> RelG σ Δ Ξ' R R'.
Proof.
  intros H Hi. pose proof (RelG_mono σ Ξ R R' rid Ξ' H (ext_incl _ _ Hi)) as H'.
  rewrite !ren_tms_id in H'. exact H'.
Qed.

Definition gcat {D Γ Δ} (h : args2 Δ (map gspec D)) (g : args2 Δ (map gspec Γ)) : args2 Δ (map gspec (D ++ Γ)) :=
  gvec (D ++ Γ) (fun σ x => match vsplit D x with inl z => aget (vmapg z) h | inr y => aget (vmapg y) g end).

Lemma gcat_vl {D Γ Δ} h g σ (z : var D σ) : aget (vmapg (vl Γ z)) (@gcat D Γ Δ h g) = aget (vmapg z) h.
Proof. unfold gcat. rewrite aget_gvec, vsplit_vl. reflexivity. Qed.

Lemma gcat_vr {D Γ Δ} h g σ (y : var Γ σ) : aget (vmapg (vr D y)) (@gcat D Γ Δ h g) = aget (vmapg y) g.
Proof. unfold gcat. rewrite aget_gvec, vsplit_vr. reflexivity. Qed.

Lemma RelA_gcat D Γ {Δ} (Ξ : list (form2 Δ)) h h' g g' :
  RelA D Ξ h h' -> RelA Γ Ξ g g' -> RelA (D ++ Γ) Ξ (@gcat D Γ Δ h g) (gcat h' g').
Proof.
  intros Hh Hg. apply RelA_gvec. intros σ x.
  destruct (vsplit D x) as [z|y]; [apply RelA_get, Hh|apply RelA_get, Hg].
Qed.

(** ** Le lemme fondamental *)

Theorem fundamental (Hgab : gab_ok) :
  (forall Γ s (t : tm1 Γ s) Δ (Ξ : list (form2 Δ)) (g g' : args2 Δ (map gspec Γ)),
      RelA Γ Ξ g g' -> RelV s Ξ (trv t (gid Γ) g) (trv t (gid Γ) g')) /\
  (forall Γ Θ (a : Terms.args Sym1 Γ Θ) Δ (Ξ : list (form2 Δ)) (g g' : args2 Δ (map gspec Γ)),
      RelA Γ Ξ g g' -> RelA Θ Ξ (trvec a g) (trvec a g')).
Proof.
  apply tm_args_ind.
  - intros Γ σ x a IH Δ Ξ g g' Hg. destruct σ as [D c].
    rewrite (trv_tvar x a g), (trv_tvar x a g'). pose proof (RelA_get _ _ g g' _ x Hg) as Hx. cbn [RelG] in Hx.
    apply (Hx Δ rid Ξ (ext_refl Ξ)). apply RelA_fix. apply IH, Hg.
  - intros Γ σ f a IH Δ Ξ g g' Hg. rewrite !trv_tsym. apply Hgab, IH, Hg.
  - intros. exact I.
  - intros Γ σ Θ u IHu a IHa Δ Ξ g g' Hg. unfold trvec. rewrite !tra_acons. split.
    + destruct σ as [D c]. cbn [dom cod] in IHu. cbn [RelG vcomp vmap map ahd].
      intros Δ' ρ Ξ' Hx h h' Hh. apply RelA_fix in Hh.
      rewrite (gapp_trtms u g ρ h (gcat h (vren g ρ))), (gapp_trtms u g' ρ h' (gcat h' (vren g' ρ))).
      * apply IHu. apply RelA_gcat; [exact Hh|]. rewrite <- !ren_args_vren. exact (RelA_mono _ _ _ _ _ _ Hg Hx).
      * intros; apply gcat_vl.
      * intros; rewrite gcat_vr, aget_vren; reflexivity.
      * intros; apply gcat_vl.
      * intros; rewrite gcat_vr, aget_vren; reflexivity.
    + apply IHa, Hg.
Qed.

(** ** Le théorème de traduction *)

Lemma Alls_P {Δ} (Ξ : list (form2 Δ)) (φ ψ : form2 Δ) :
  prov2 Ξ (Alls (vblk P1) (Iff (ren_tm φ (wk (A P1))) (ren_tm ψ (wk (A P1))))) -> prov2 Ξ (Iff φ ψ).
Proof.
  assert (G : forall K, (forall σ, var (blk K) σ -> False) ->
            prov2 Ξ (Alls K (Iff (ren_tm φ (wk (blk K))) (ren_tm ψ (wk (blk K))))) -> prov2 Ξ (Iff φ ψ)).
  { intros [|k K] HK H; [|destruct (HK _ vz)].
    eapply p_eq; [|exact H]. cbn [Alls].
    assert (E : forall χ : form2 Δ, ren_tm χ (wk (blk [])) = χ)
      by (intros χ; transitivity (ren_tm χ rid); [apply ren_ext; reflexivity|apply ren_id]).
    rewrite !E. reflexivity. }
  apply G, (tl_P T).
Qed.

Theorem translation_sound_proof : obligations -> translation_sound.
Proof.
  intros (Hper & Hgab & Hconv & Hrules) Γ Ξ φ H. unfold provable in H.
  induction H as [Γ Ξ φ Hin|Γ Ξ φ ψ Hc H IH|Γ Ξ i v Hp IH]; intros Δ Ξ2 g Hg.
  - apply p_ax, in_or_app; right. exact (in_map (fun ψ => ltrv ψ (gid Γ) g) Ξ φ Hin).
  - specialize (IH Δ Ξ2 g Hg).
    assert (Hg' : RelA Γ (Ξ2 ++ map (fun ψ => ltrv ψ (gid Γ) g) Ξ) g g)
      by (apply (RelA_incl _ Ξ2); [exact Hg|apply incl_appl, incl_refl]).
    pose proof (Hconv Γ P1 φ ψ Hc Δ _ g g Hg') as Hr. unfold RelV in Hr.
    destruct (eqs1 P1 P1) as [_|n]; [|exfalso; exact (n eq_refl)].
    rewrite !trv_P in Hr. exact (p_iff1 _ _ _ (Alls_P _ _ _ Hr) IH).
  - assert (HgW : RelA Γ (Ξ2 ++ map (fun ψ => ltrv ψ (gid Γ) g) Ξ) g g)
      by (apply (RelA_incl _ Ξ2); [exact Hg|apply incl_appl, incl_refl]).
    rewrite (ltrv_vsubst (d_concl (l_rules Sym1 L1 i)) v (map gspec Γ) (gid Γ) g (trvec v g)
               (fun σ x => aget_trvec x v g)).
    apply (Hrules i Δ _ (trvec v g)).
    + exact (proj2 (fundamental Hgab) _ _ v _ _ g g HgW).
    + intros p Hin Δ' ρw Ξ' Hx e He.
      assert (Hx2 : ext Ξ2 ρw Ξ').
      { intros χ Hχ. apply Hx. apply in_map_iff in Hχ as [χ0 [<- Hχ0]].
        apply (in_map (fun φ => ren_tm φ ρw)), in_or_app; left; exact Hχ0. }
      assert (Hk : RelA (p_ext p ++ Γ) Ξ' (gcat e (vren g ρw)) (gcat e (vren g ρw))).
      { apply RelA_gcat; [exact He|]. rewrite <- ren_args_vren. exact (RelA_mono _ _ _ _ ρw _ Hg Hx2). }
      specialize (IH p Hin Δ' Ξ' _ Hk). unfold inst_hyps, inst_goal in IH.
      assert (KEQ : forall χ : form1 (p_ext p ++ d_ctx (l_rules Sym1 L1 i)),
        ltrv (vsubst χ (vup (p_ext p) v)) (gid (p_ext p ++ Γ)) (gcat e (vren g ρw))
        = ltrv χ (genv_app (p_ext p) (d_ctx (l_rules Sym1 L1 i))) (vcat _ e (vren (trvec v g) ρw))).
      { intros χ. rewrite (ltrv_vsubst χ _ _ _ _ (gcat e (vren (trvec v g) ρw))).
        - symmetry. apply ltrv_gid. intros σ x. vcase x; unfold genv_app.
          + rewrite gcat_vl, vsplit_vl, aget_vcat_l. reflexivity.
          + rewrite gcat_vr, vsplit_vr, aget_vcat_r. reflexivity.
        - intros σ x. vcase x.
          + rewrite gcat_vl. unfold vup. rewrite aget_vcat_l, aget_etas, trtms_eta, vsubst_eta.
            unfold gid. rewrite gcat_vl. reflexivity.
          + rewrite gcat_vr, aget_vren, aget_trvec, ren_vsubst_tms.
            unfold vup. rewrite aget_vcat_r. unfold vren at 2. rewrite aget_vmap, trtms_ren.
            apply trtms_canon_eq. intros τ y. unfold gid, wk. rewrite gcat_vr, aget_vren. reflexivity. }
      rewrite KEQ in IH. eapply p_weaken; [exact IH|].
      intros χ Hχ. apply in_app_or in Hχ as [Hχ|Hχ]; [apply in_or_app; left; exact Hχ|].
      rewrite map_app in Hχ. apply in_app_or in Hχ as [Hχ|Hχ].
      * apply in_or_app; right. unfold vsubst_list in Hχ. rewrite map_map in Hχ.
        apply in_map_iff in Hχ as [h0 [E0 Hh0]]. subst χ. cbn beta. rewrite KEQ.
        exact (in_map (fun h => ltrv h (genv_app (p_ext p) (d_ctx (l_rules Sym1 L1 i)))
                                     (vcat _ e (vren (trvec v g) ρw))) _ _ Hh0).
      * apply in_or_app; left. unfold wk_list in Hχ. rewrite map_map in Hχ.
        apply in_map_iff in Hχ as [ψ0 [E0 Hψ0]]. subst χ. cbn beta. rewrite ltrv_ren.
        rewrite (ltrv_canon ψ0 _ _ (gcat e (vren g ρw)) (map gspec Γ) (gid Γ) (vren g ρw))
          by (intros σ x; unfold gid, wk; rewrite gcat_vr; reflexivity).
        rewrite <- ren_ltrv. apply Hx. apply (in_map (fun φ => ren_tm φ ρw)).
        apply in_or_app; right. exact (in_map (fun ψ => ltrv ψ (gid Γ) g) Ξ ψ0 Hψ0).
Qed.


(** ** Le cas du premier ordre *)

Lemma catr_vl {K : list qsort} {Δ} (ξ : ren (blk K) Δ) τ (z : var (blk K) τ) : catr ξ τ (vl Δ z) = ξ τ z.
Proof. unfold catr. rewrite vsplit_vl. reflexivity. Qed.

Lemma catr_vr {K : list qsort} {Δ} (ξ : ren (blk K) Δ) τ (y : var Δ τ) : catr ξ τ (vr (blk K) y) = y.
Proof. unfold catr. rewrite vsplit_vr. reflexivity. Qed.

(** Les blocs b1, b2, b3 envoyés sur des blocs donnés. *)
Definition pair2 {s Δ} (x y : ren (A s) Δ) : ren (A s ++ (A s ++ [])) Δ :=
  fun τ v => match vsplit (A s) v with
             | inl z => x τ z
             | inr v' => match vsplit (A s) v' with
                         | inl z => y τ z
                         | inr w => False_rect _ (var_nil w)
                         end
             end.

Definition pair3 {s Δ} (x y u : ren (A s) Δ) : ren (A s ++ (A s ++ (A s ++ []))) Δ :=
  fun τ v => match vsplit (A s) v with
             | inl z => x τ z
             | inr v' => pair2 y u τ v'
             end.

Lemma p_sym (Hper : per_ok) s (Hs : s <> P1) {Δ} (Ξ : list (form2 Δ)) (x y : ren (A s) Δ) :
  prov2 Ξ (Evv s x y) -> prov2 Ξ (Evv s y x).
Proof.
  intros H. apply (p_cut _ _ _ H).
  pose proof (p_ren _ _ (pair2 x y) (Evv s x y :: Ξ) (proj1 (Hper s Hs))) as H'.
  rewrite ren_Evv in H'. eapply p_eq; [|apply H'].
  - apply Evv_ext; intros τ z; unfold pair2, b1, b2; rewrite ?vsplit_vl, ?vsplit_vr, ?vsplit_vl; reflexivity.
  - intros χ [<-|[]]. left. rewrite ren_Evv. apply Evv_ext; intros τ z; unfold pair2, b1, b2;
      rewrite ?vsplit_vl, ?vsplit_vr, ?vsplit_vl; reflexivity.
Qed.

Lemma p_trans (Hper : per_ok) s (Hs : s <> P1) {Δ} (Ξ : list (form2 Δ)) (x y u : ren (A s) Δ) :
  prov2 Ξ (Evv s x y) -> prov2 Ξ (Evv s y u) -> prov2 Ξ (Evv s x u).
Proof.
  intros H1 H2. apply (p_cut _ _ _ H1). apply (p_cut (Evv s x y :: Ξ) _ _ (p_weaken _ _ _ H2 (incl_tl _ (incl_refl _)))).
  pose proof (p_ren _ _ (pair3 x y u) (Evv s y u :: Evv s x y :: Ξ) (proj2 (Hper s Hs))) as H'.
  rewrite ren_Evv in H'. eapply p_eq; [|apply H'].
  - apply Evv_ext; intros τ z; unfold pair3, pair2, b1, b3; rewrite ?vsplit_vl, ?vsplit_vr, ?vsplit_vl; reflexivity.
  - intros χ [<-|[<-|[]]].
    + right; left. rewrite ren_Evv. apply Evv_ext; intros τ z; unfold pair3, pair2, b1, b2;
        rewrite ?vsplit_vl, ?vsplit_vr, ?vsplit_vl; reflexivity.
    + left. rewrite ren_Evv. apply Evv_ext; intros τ z; unfold pair3, pair2, b2, b3;
        rewrite ?vsplit_vl, ?vsplit_vr, ?vsplit_vl, ?vsplit_vr, ?vsplit_vl; reflexivity.
Qed.

Lemma gapp_sing {Δ} s (x : ren (A s) Δ) {Δ'} (ρ : ren Δ Δ') (h : args2 Δ' (map gspec [])) :
  gapp (D:=[]) (s:=s) (sing s x) ρ h = Evv s (fun τ z => vr (A s) (ρ τ (x τ z))) (fun τ z => vl Δ' z).
Proof.
  unfold gapp, sing, Evv. rewrite ren_vsubst, vsubst_vsubst. f_equal.
  apply vec_ext; intros σ v. unfold vget. rewrite aget_vcomp, aget_vren. vcase v.
  - rewrite !aget_vcat_l. unfold vals. rewrite !aget_etas, eta_ren, upr_vr, vsubst_eta, aget_vcat_r, aget_etas.
    reflexivity.
  - rewrite !aget_vcat_r. unfold vals. rewrite !aget_etas, eta_ren, upr_vl, vsubst_eta, !aget_vcat_l, aget_etas.
    reflexivity.
Qed.

Lemma sing_good (Hper : per_ok) s (Hs : s <> P1) {Δ} (Ξ : list (form2 Δ)) (x : ren (A s) Δ) :
  prov2 Ξ (Dv s x) -> RelG (ι s) Δ Ξ (sing s x) (sing s x).
Proof.
  intros HD. cbn [RelG]. intros Δ' ρ Ξ' Hx h h' _. rewrite !gapp_sing.
  pose proof (p_ren _ _ ρ Ξ' HD Hx) as HD'. unfold Dv in HD'. rewrite ren_Evv in HD'.
  unfold RelV. destruct (eqs1 s P1) as [e|_]; [exfalso; exact (Hs e)|].
  assert (Tot : prov2 Ξ' (Exs (vblk s) (And (Dv s b1) (Evv s (fun τ z => vr (A s) (ρ τ (x τ z)))
                                                             (fun τ z => vl Δ' z))))).
  { apply (p_ExsI (vblk s) _ _ (fun τ z => ρ τ (x τ z))). unfold Dv. rewrite ren_And, !ren_Evv.
    apply p_andI; (eapply p_eq; [|exact HD']); apply Evv_ext; intros τ z; unfold b1;
      first [rewrite (catr_vl (K := vblk s)); reflexivity|rewrite (catr_vr (K := vblk s)); reflexivity]. }
  split; [exact Tot|split; [exact Tot|]].
  apply p_AllsI, p_AllsI, p_impI, p_impI. rewrite !ren_Evv.
  apply (p_trans Hper s Hs _ _ (fun τ z => vr (A s) (vr (A s) (ρ τ (x τ z))))).
  - apply p_sym; [exact Hper|exact Hs|]. apply p_ax. right; left.
    apply Evv_ext; intros τ z; unfold b1; vsimp; reflexivity.
  - apply p_ax. left. apply Evv_ext; intros τ z; unfold b2; rewrite ?vsplit_vl, ?vsplit_vr; reflexivity.
Qed.

Lemma sings_good (Hper : per_ok) S : Forall (fun s => s <> P1) S -> good (ctx_of S) (doms S) (sings S).
Proof.
  induction S as [|s S IH]; intros HS; [exact I|]. inversion HS as [|s' S' Hs HS']; subst.
  split.
  - apply sing_good; [exact Hper|exact Hs|]. apply p_ax; left; reflexivity.
  - cbn [sings atl]. rewrite <- ren_args_vren. apply (RelA_mono _ (doms S)); [exact (IH HS')|].
    intros χ Hχ; right; exact Hχ.
Qed.

Theorem translation_fo_proof : obligations -> translation_fo.
Proof.
  intros Hob S Ξ φ HS H. destruct Hob as (Hper & Hrest).
  exact (translation_sound_proof (conj Hper Hrest) _ _ _ H (bctx S) (doms S) (sings S) (sings_good Hper S HS)).
Qed.


(** * Les symboles logiques standard *)

(** ** La sorte des propositions : un bloc de valeurs vide *)

Ltac killP := match goal with y : var (A P1) _ |- _ => destruct (tl_P T _ y) end.
Ltac killnil := match goal with y : var [] _ |- _ => destruct (var_nil y) end.

Definition zP {Δ} : ren (A P1) Δ := fun σ z => False_rect _ (tl_P T σ z).

Definition pv {Δ} : args2 Δ (A P1) := vals P1 zP.

Lemma argsP_eq {Δ} (a b : args2 Δ (A P1)) : a = b.
Proof. apply args_ext; intros σ z. destruct (tl_P T σ z). Qed.

Definition unP {Δ} : ren (A P1 ++ Δ) Δ :=
  fun σ x => match vsplit (A P1) x with inl z => False_rect _ (tl_P T σ z) | inr y => y end.

Lemma unP_vr {Δ σ} (y : var Δ σ) : unP σ (vr (A P1) y) = y.
Proof. unfold unP. rewrite vsplit_vr. reflexivity. Qed.

Lemma wk_unP {Δ} (B : form2 (A P1 ++ Δ)) : ren_tm (ren_tm B unP) (wk (A P1)) = B.
Proof.
  rewrite ren_ren. etransitivity; [|apply ren_id]. apply ren_ext; intros σ x.
  vcase x; [destruct (tl_P T _ z)|]. unfold rcomp, wk. rewrite unP_vr. reflexivity.
Qed.

Lemma ren_tms_wk_unP {Δ σ} (u : tms Sym2 Δ σ) : ren_tms (ren_tms u (wk (A P1))) unP = u.
Proof.
  rewrite ren_tms_ren. unfold ren_tms. etransitivity; [|apply ren_id]. apply ren_ext; intros τ x.
  unfold rcomp. vcase x; vsimp; [reflexivity|]. unfold wk. rewrite unP_vr. reflexivity.
Qed.

Lemma RelV_P {Δ} (Ξ : list (form2 Δ)) B B' :
  RelV P1 Ξ B B' <-> prov2 Ξ (Iff (ren_tm B unP) (ren_tm B' unP)).
Proof.
  unfold RelV. destruct (eqs1 P1 P1) as [_|n]; [|exfalso; exact (n eq_refl)]. split; intros H.
  - rewrite <- (wk_unP B), <- (wk_unP B') in H. exact (Alls_P _ _ _ H).
  - apply p_AllsI. rewrite <- (wk_unP B), <- (wk_unP B'), <- ren_Iff.
    exact (p_ren _ _ _ _ H (fun χ Hχ => Hχ)).
Qed.

Lemma gapp_P {Δ D} (R : tm2 ((A P1 ++ map gspec D) ++ Δ) P2) {Δ'} (ρ : ren Δ Δ')
  (h : args2 Δ' (map gspec D)) :
  ren_tm (gapp (D:=D) (s:=P1) R ρ h) unP
  = happ (Spec (A P1 ++ map gspec D) P2) (ren_tm R (upr (A P1 ++ map gspec D) ρ)) (vcat (A P1) pv h).
Proof.
  unfold gapp. rewrite ren_vsubst, happ_vsubst. cbn [dom]. f_equal.
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vren. vcase x.
  - rewrite !aget_vcat_l. vcase z; [killP|].
    rewrite !aget_vcat_r, aget_vren, ren_tms_wk_unP. reflexivity.
  - rewrite !aget_vcat_r, aget_etas, aget_vid, eta_ren, unP_vr. reflexivity.
Qed.

Lemma gab_inst_P {D} (f : Sym1 (Spec D P1)) {Δ} (g : args2 Δ (map gspec D)) :
  ren_tm (gab_inst f g) unP = vsubst (tl_gab T _ f) (vcat (A P1) pv g).
Proof.
  unfold gab_inst. rewrite ren_vsubst. f_equal. cbn [cod dom].
  apply vec_ext; intros σ x; unfold vget. rewrite aget_vren. vcase x.
  - destruct (tl_P T _ z).
  - rewrite !aget_vcat_r, aget_vren, ren_tms_wk_unP. reflexivity.
Qed.

Lemma ltrv_tsym_P {Γ D} (f : Sym1 (Spec D P1)) (a : Terms.args Sym1 Γ D) G (ρ : genv Γ G) {Δ}
  (V : vec Sym2 G Δ) :
  ltrv (tsym f a) ρ V = vsubst (tl_gab T _ f) (vcat (A P1) pv (vcomp (tra a G ρ) V)).
Proof.
  unfold ltrv, ltr. cbn [tr]. rewrite vsubst_vsubst, vcomp_vcat. cbn [cod dom]. f_equal. f_equal.
  apply argsP_eq.
Qed.

(** Les variables de D ++ Γ vers les graphes de D, puis par ρ. *)
Definition genv_cat (D : ctx Srt1) {Γ G} (ρ : genv Γ G) : genv (D ++ Γ) (map gspec D ++ G) :=
  fun σ x => match vsplit D x with inl z => vl G (vmapg z) | inr y => vr (map gspec D) (ρ σ y) end.

(** Appliquer un graphe traduit de sorte P1. *)
Lemma happ_trtms_P {Γ D} (u : tms Sym1 Γ (Spec D P1)) G (ρ : genv Γ G) {Δ} (V : vec Sym2 G Δ)
  (a0 : args2 Δ (A P1)) (h : args2 Δ (map gspec D)) :
  happ (Spec (A P1 ++ map gspec D) P2) (vsubst_tms (trtms u G ρ) V) (vcat (A P1) a0 h)
  = ltrv u (genv_cat D ρ) (vcat (map gspec D) h V).
Proof.
  rewrite happ_vsubst. cbn [dom]. rewrite vsubst_tms_vup, vsubst_vsubst, trtms_Spec. cbn [dom gspec].
  unfold ltrv, ltr. apply tr_canon_eq.
  - intros σ x. unfold genv_cat. rewrite aget_vcomp. vcase x; vsimp; unfold vup.
    + rewrite vsplit_vl, aget_vcat_l, aget_etas, vsubst_eta, aget_vcat_l, aget_vcat_r, !aget_vcat_l.
      reflexivity.
    + rewrite vsplit_vr, !aget_vcat_r, aget_vren, vsubst_tms_ren.
      rewrite <- (vsubst_tms_vid (aget (ρ σ z) V)) at 2. f_equal.
      apply vec_ext; intros τ y; unfold vget. rewrite aget_vpre. unfold wk. rewrite aget_vcat_r. reflexivity.
  - intros τ z. destruct (tl_P T τ z).
Qed.

(** Une variable de sorte P1 appliquée. *)
Lemma ltrv_tvar_P {Γ D} (x : var Γ (Spec D P1)) (a : Terms.args Sym1 Γ D) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (tvar x a) (gid Γ) g
  = happ (Spec (A P1 ++ map gspec D) P2) (aget (vmapg x) g) (vcat (A P1) pv (trvec a g)).
Proof.
  unfold ltrv, ltr. cbn [tr gvar]. rewrite (vsubst_tvar (B := A P1 ++ map gspec D) (b := P2)).
  rewrite vsubst_args_vcomp, vcomp_vcat. unfold trvec. f_equal. f_equal. apply argsP_eq.
Qed.


(** ** ∀ et ∃ itérés : éliminations *)

Lemma p_allE (k : qsort) {Δ} (Ξ : list (form2 Δ)) (φ : form2 (ι (projT1 k) :: Δ)) (t : tm2 Δ (projT1 k)) :
  prov2 Ξ (All1 k φ) -> prov2 Ξ (vsubst φ (Arrow.inst1 t)).
Proof. apply (@all_E _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) _ _ (Iall _ (projT2 k))). Qed.

Lemma p_exE (k : qsort) {Δ} (Ξ : list (form2 Δ)) (φ : form2 (ι (projT1 k) :: Δ)) (χ : form2 Δ) :
  prov2 Ξ (Ex1 k φ) -> prov2 (φ :: wk_list [ι (projT1 k)] Ξ) (ren_tm χ (wk [ι (projT1 k)])) ->
  prov2 Ξ χ.
Proof. apply (@ex_E _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) _ _ (Iex _ (projT2 k))). Qed.

Lemma p_AllsE K {Δ} (Ξ : list (form2 Δ)) (φ : form2 (blk K ++ Δ)) (ξ : ren (blk K) Δ) :
  prov2 Ξ (Alls K φ) -> prov2 Ξ (ren_tm φ (catr ξ)).
Proof.
  revert Δ Ξ φ ξ; induction K as [|k K IH]; intros Δ Ξ φ ξ H; cbn [Alls blk map] in *.
  - eapply p_eq; [|exact H]. symmetry. etransitivity; [|apply ren_id]. apply ren_ext; reflexivity.
  - apply (IH _ _ _ (fun τ z => ξ τ (vs z))) in H. rewrite ren_All1 in H.
    apply (p_allE k _ _ (@tvar _ Sym2 Δ (ι (projT1 k)) (ξ _ vz) anil)) in H.
    eapply p_eq; [|exact H]. symmetry.
    rewrite ren_as_vsubst, !vsubst_ren. f_equal.
    apply vec_ext; intros σ x. unfold vget. rewrite !aget_vpre, aget_vid.
    revert σ x. refine (var_inv _ _ _); [reflexivity|].
    intros σ y. rewrite catr_cons. unfold Arrow.inst1. cbn. rewrite ?aget_vid. reflexivity.
Qed.

Lemma ren_wk_wk {Δ} (χ : form2 Δ) τ (Λ : ctx Srt2) :
  ren_tm (ren_tm χ (wk Λ)) (wk [τ]) = ren_tm χ (wk (τ :: Λ)).
Proof. rewrite ren_ren. apply ren_ext; reflexivity. Qed.

Lemma p_ExsE K {Δ} (Ξ : list (form2 Δ)) (φ : form2 (blk K ++ Δ)) (χ : form2 Δ) :
  prov2 Ξ (Exs K φ) ->
  prov2 (φ :: map (fun ψ => ren_tm ψ (wk (blk K))) Ξ) (ren_tm χ (wk (blk K))) -> prov2 Ξ χ.
Proof.
  revert Δ Ξ φ χ; induction K as [|k K IH]; intros Δ Ξ φ χ H1 H2; cbn [Exs blk map] in *.
  - rewrite ren_wk_nil in H2. rewrite (map_ext _ (fun ψ => ψ) (fun ψ => ren_wk_nil ψ)), map_id in H2.
    exact (p_cut _ _ _ H1 H2).
  - apply (IH _ _ _ _ H1).
    apply (p_exE k _ φ); [apply p_ax; left; reflexivity|].
    eapply p_weaken; [eapply p_eq; [|exact H2]|].
    + symmetry. apply ren_wk_wk.
    + intros ψ [<-|Hψ]; [left; reflexivity|right]. unfold wk_list. apply in_map_iff in Hψ as [ψ0 [<- Hψ0]].
      apply in_map_iff. exists (ren_tm ψ0 (wk (blk K))). split; [apply ren_wk_wk|].
      right. apply (in_map (fun ψ => ren_tm ψ (wk (blk K)))), Hψ0.
Qed.

(** ** Graphes de valeurs : évaluation et singletons *)

(** Le graphe G est vrai des valeurs x. *)
Definition atv {Δ} s (G : tms Sym2 Δ (gspec (ι s))) (x : ren (A s) Δ) : form2 Δ :=
  happ (Spec (A s ++ []) P2) G (vcat (A s) (vals s x) anil).

Lemma atv_sing {Δ} s (x y : ren (A s) Δ) : atv s (sing s x) y = Evv s x y.
Proof.
  unfold atv, sing, Evv. rewrite happ_vsubst, vsubst_vsubst. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vcomp. vcase v.
  - rewrite !aget_vcat_l. unfold vals. rewrite !aget_etas, vsubst_eta, aget_vcat_r, aget_vid. reflexivity.
  - rewrite !aget_vcat_r. unfold vals. rewrite !aget_etas, vsubst_eta, !aget_vcat_l, ?aget_etas. reflexivity.
Qed.

Lemma ren_atv {Δ} s (G : tms Sym2 Δ (gspec (ι s))) (x : ren (A s) Δ) {Δ'} (ξ : ren Δ Δ') :
  ren_tm (atv s G x) ξ = atv s (ren_tms G ξ) (fun τ z => ξ τ (x τ z)).
Proof.
  unfold atv, ren_tms. rewrite !happ_vsubst, ren_vsubst, vsubst_ren. cbn [dom gspec]. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vren, aget_vpre. vcase v; vsimp.
  - rewrite !aget_vcat_l. vcase z.
    + rewrite !aget_vcat_l. unfold vals. rewrite !aget_etas, eta_ren. reflexivity.
    + killnil.
  - rewrite !aget_vcat_r, !aget_vid, eta_ren. reflexivity.
Qed.

Lemma ren_sing {Δ} s (x : ren (A s) Δ) {Δ'} (ξ : ren Δ Δ') :
  ren_tms (sing s x) ξ = sing s (fun τ z => ξ τ (x τ z)).
Proof.
  unfold sing, ren_tms. cbn [dom gspec map]. rewrite ren_vsubst. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vren. vcase v.
  - rewrite !aget_vcat_l. unfold vals. rewrite !aget_etas, eta_ren, upr_vr. reflexivity.
  - rewrite !aget_vcat_r. unfold vals. rewrite !aget_etas, eta_ren, upr_vl. reflexivity.
Qed.

Lemma vsubst_sing {Δ} s (x : ren (A s) Δ) {Δ'} (U : vec Sym2 Δ Δ') (x' : ren (A s) Δ') :
  (forall τ z, aget (x τ z) U = eta τ (x' τ z)) -> vsubst_tms (sing s x) U = sing s x'.
Proof.
  intros H. unfold sing. rewrite vsubst_tms_vup. cbn [dom gspec map]. rewrite vsubst_vsubst. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vcomp. vcase v.
  - rewrite !aget_vcat_l. unfold vals. rewrite !aget_etas, vsubst_eta. unfold vup.
    rewrite aget_vcat_r. unfold vren. rewrite aget_vmap, H, eta_ren. reflexivity.
  - rewrite !aget_vcat_r. unfold vals. rewrite !aget_etas, vsubst_eta. unfold vup.
    rewrite aget_vcat_l, aget_etas. reflexivity.
Qed.

Lemma ren_gapp_atv {Δ} s (G : tms Sym2 Δ (gspec (ι s))) {Δ'} (ρ : ren Δ Δ') (h : args2 Δ' (map gspec []))
  {Δ''} (r : ren (A s ++ Δ') Δ'') :
  ren_tm (gapp (D:=[]) (s:=s) G ρ h) r
  = atv s (ren_tms G (fun σ v => r σ (vr (A s) (ρ σ v)))) (fun τ z => r τ (vl Δ' z)).
Proof.
  unfold gapp, atv, ren_tms. cbn [dom gspec map]. rewrite ren_vsubst, happ_vsubst, vsubst_ren, vsubst_ren.
  f_equal. apply vec_ext; intros σ v; unfold vget. rewrite !aget_vpre. unfold vren. rewrite aget_vmap. vcase v; vsimp.
  - rewrite !aget_vcat_l. vcase z.
    + rewrite !aget_vcat_l. unfold vals. rewrite !aget_etas, eta_ren. reflexivity.
    + killnil.
  - rewrite !aget_vcat_r, aget_etas, aget_vid, eta_ren. reflexivity.
Qed.


(** ** Graphes de valeurs : totalité et fonctionnalité *)

Lemma atv_ext {Δ} s (G G' : tms Sym2 Δ (gspec (ι s))) (x x' : ren (A s) Δ) :
  G = G' -> (forall τ z, x τ z = x' τ z) -> atv s G x = atv s G' x'.
Proof. intros <- H. unfold atv. rewrite (vals_ext s x x' H). reflexivity. Qed.

Definition TotF {Δ} s (G : tms Sym2 Δ (gspec (ι s))) : form2 Δ :=
  Exs (vblk s) (And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1)).

Definition MFun {Δ} s (Ξ : list (form2 Δ)) (G G' : tms Sym2 Δ (gspec (ι s))) : Prop :=
  forall Δ' (ρ : ren Δ Δ') Ξ' (x y : ren (A s) Δ'), ext Ξ ρ Ξ' ->
    prov2 Ξ' (atv s (ren_tms G ρ) x) -> prov2 Ξ' (atv s (ren_tms G' ρ) y) -> prov2 Ξ' (Evv s x y).

Lemma TotF_gapp {Δ} s (G : tms Sym2 Δ (gspec (ι s))) {Δ'} (ρ : ren Δ Δ') (h : args2 Δ' (map gspec [])) :
  ren_tm (TotF s G) ρ = Exs (vblk s) (And (Dv s b1) (gapp (D:=[]) (s:=s) G ρ h)).
Proof.
  unfold TotF, Dv. rewrite ren_Exs, ren_And, ren_Evv, ren_atv. f_equal. f_equal.
  - apply Evv_ext; intros τ z; unfold b1; apply upr_vl.
  - rewrite <- (ren_id (gapp _ _ _)), ren_gapp_atv. apply atv_ext.
    + rewrite ren_tms_ren. apply ren_tms_ext. intros σ v. unfold rcomp, wk. apply upr_vr.
    + intros τ z. unfold b1. apply upr_vl.
Qed.

Lemma ext_map {Δ} (Ξ : list (form2 Δ)) {Δ'} (ρ : ren Δ Δ') : ext Ξ ρ (map (fun ψ => ren_tm ψ ρ) Ξ).
Proof. intros χ H; exact H. Qed.

Lemma ext_incl_r {Δ} (Ξ : list (form2 Δ)) {Δ'} (ρ : ren Δ Δ') Ξ' Ξ'' :
  ext Ξ ρ Ξ' -> incl Ξ' Ξ'' -> ext Ξ ρ Ξ''.
Proof. intros H1 H2 χ H; apply H2, H1, H. Qed.

Lemma TotF_intro {Δ} s (Ξ : list (form2 Δ)) G (x : ren (A s) Δ) :
  prov2 Ξ (Dv s x) -> prov2 Ξ (atv s G x) -> prov2 Ξ (TotF s G).
Proof.
  intros H1 H2. unfold TotF. apply (p_ExsI (vblk s) _ _ x). unfold Dv.
  rewrite ren_And, ren_Evv, ren_atv. apply p_andI.
  - eapply p_eq; [|exact H1]. apply Evv_ext; intros τ z; unfold b1; symmetry; apply (catr_vl (K := vblk s)).
  - eapply p_eq; [|exact H2]. apply atv_ext.
    + rewrite ren_tms_ren. etransitivity; [symmetry; apply ren_tms_id|]. apply ren_tms_ext.
      intros σ v. unfold rcomp, wk. symmetry. apply (catr_vr (K := vblk s)).
    + intros τ z; unfold b1; symmetry; apply (catr_vl (K := vblk s)).
Qed.

Lemma TotF_elim {Δ} s (Ξ : list (form2 Δ)) G (χ : form2 Δ) :
  prov2 Ξ (TotF s G) ->
  prov2 (And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1) :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ)
        (ren_tm χ (wk (A s))) ->
  prov2 Ξ χ.
Proof. apply p_ExsE. Qed.

Lemma TotF_ren {Δ} s (Ξ : list (form2 Δ)) G {Δ'} (ρ : ren Δ Δ') Ξ' :
  prov2 Ξ (TotF s G) -> ext Ξ ρ Ξ' -> prov2 Ξ' (TotF s (ren_tms G ρ)).
Proof.
  intros H Hx. pose proof (p_ren _ _ _ _ H Hx) as H'.
  rewrite (TotF_gapp s G ρ anil) in H'. rewrite <- (ren_id (TotF s (ren_tms G ρ))), (TotF_gapp _ _ rid anil).
  assert (E : gapp (D:=[]) (s:=s) (ren_tms G ρ) rid anil = gapp (D:=[]) (s:=s) G ρ anil)
    by exact (gapp_ren (D:=[]) (s:=s) G ρ rid anil).
  rewrite E. exact H'.
Qed.

Lemma MFun_ren {Δ} s (Ξ : list (form2 Δ)) G G' {Δ'} (ρ : ren Δ Δ') Ξ' :
  MFun s Ξ G G' -> ext Ξ ρ Ξ' -> MFun s Ξ' (ren_tms G ρ) (ren_tms G' ρ).
Proof.
  intros F Hx Δ'' ρ' Ξ'' x y Hx' H1 H2. rewrite !ren_tms_ren in H1, H2.
  exact (F _ _ _ x y (ext_trans _ _ _ _ _ Hx Hx') H1 H2).
Qed.

(** L'instance de la formule de fonctionnalité de [RelV]. *)
Lemma fun_inst s {Δ} (Ξ : list (form2 Δ)) (B B' : form2 (A s ++ Δ)) (x y : ren (A s) Δ) :
  prov2 Ξ (Alls (vblk s) (Alls (vblk s)
      (Imp (ren_tm B (upr (A s) (wk (A s))))
           (Imp (ren_tm B' (fun τ v => match vsplit (A s) v with
                                       | inl z => vr (A s) (vl Δ z)
                                       | inr y => vr (A s) (vr (A s) y)
                                       end))
                (Evv s b1 b2))))) ->
  prov2 Ξ (Imp (ren_tm B (catr x)) (Imp (ren_tm B' (catr y)) (Evv s x y))).
Proof.
  intros H. apply (p_AllsE (vblk s) _ _ y) in H. rewrite ren_Alls in H.
  apply (p_AllsE (vblk s) _ _ x) in H. rewrite ren_ren in H.
  eapply p_eq; [|exact H]. rewrite !ren_Imp, !ren_ren, ren_Evv. f_equal; [|f_equal].
  - apply ren_ext; intros τ v. unfold rcomp. vcase v; change (A s) with (blk (vblk s)) in *; unfold wk;
      repeat rewrite ?upr_vl, ?upr_vr, ?vsplit_vl, ?vsplit_vr, ?catr_vl, ?catr_vr; reflexivity.
  - apply ren_ext; intros τ v. unfold rcomp. vcase v; change (A s) with (blk (vblk s)) in *; unfold wk;
      repeat rewrite ?upr_vl, ?upr_vr, ?vsplit_vl, ?vsplit_vr, ?catr_vl, ?catr_vr; reflexivity.
  - apply Evv_ext; intros τ z; unfold b1, b2, rcomp; change (A s) with (blk (vblk s)) in *;
      repeat rewrite ?upr_vl, ?upr_vr, ?vsplit_vl, ?vsplit_vr, ?catr_vl, ?catr_vr; reflexivity.
Qed.

Lemma RelG_iota_elim s (Hs : s <> P1) {Δ} (Ξ : list (form2 Δ)) G G' :
  RelG (ι s) Δ Ξ G G' -> prov2 Ξ (TotF s G) /\ prov2 Ξ (TotF s G') /\ MFun s Ξ G G'.
Proof.
  intros H. cbn [RelG] in H.
  assert (HV : forall Δ' (ρ : ren Δ Δ') Ξ', ext Ξ ρ Ξ' ->
            RelV s Ξ' (gapp (D:=[]) (s:=s) G ρ anil) (gapp (D:=[]) (s:=s) G' ρ anil))
    by (intros Δ' ρ Ξ' Hx; apply H; [exact Hx|exact I]).
  pose proof (HV Δ rid Ξ (ext_refl Ξ)) as H0. unfold RelV in H0.
  destruct (eqs1 s P1) as [e|_]; [exfalso; exact (Hs e)|]. destruct H0 as (T1 & T2 & _).
  split; [|split].
  - rewrite <- (ren_id (TotF s G)), (TotF_gapp s G rid anil). exact T1.
  - rewrite <- (ren_id (TotF s G')), (TotF_gapp s G' rid anil). exact T2.
  - intros Δ' ρ Ξ' x y Hx H1 H2. pose proof (HV Δ' ρ Ξ' Hx) as H3. unfold RelV in H3.
    destruct (eqs1 s P1) as [e|_]; [exfalso; exact (Hs e)|]. destruct H3 as (_ & _ & F).
    apply (fun_inst s _ _ _ x y) in F. rewrite !ren_gapp_atv in F.
    refine (p_impE _ _ _ (p_impE _ _ _ F _) _); [eapply p_eq; [|exact H1]|eapply p_eq; [|exact H2]];
      apply atv_ext; try (apply ren_tms_ext; intros σ v); try intros τ z;
      change (A s) with (blk (vblk s)) in *; rewrite ?catr_vl, ?catr_vr; reflexivity.
Qed.

Lemma RelG_iota_intro s (Hs : s <> P1) {Δ} (Ξ : list (form2 Δ)) G G' :
  prov2 Ξ (TotF s G) -> prov2 Ξ (TotF s G') -> MFun s Ξ G G' -> RelG (ι s) Δ Ξ G G'.
Proof.
  intros T1 T2 F. cbn [RelG]. intros Δ' ρ Ξ' Hx h h' _.
  unfold RelV. destruct (eqs1 s P1) as [e|_]; [exfalso; exact (Hs e)|].
  split; [|split].
  - rewrite <- (TotF_gapp s G ρ h). exact (p_ren _ _ _ _ T1 Hx).
  - rewrite <- (TotF_gapp s G' ρ h'). exact (p_ren _ _ _ _ T2 Hx).
  - apply p_AllsI, p_AllsI, p_impI, p_impI. rewrite !ren_gapp_atv.
    refine (F _ (fun σ v => vr (A s) (vr (A s) (ρ σ v))) _ b1 b2 _ _ _).
    + eapply ext_incl_r.
      * exact (ext_trans _ _ _ _ _ (ext_trans _ _ _ _ _ Hx (ext_map Ξ' (wk (blk (vblk s)))))
                 (ext_map _ (wk (blk (vblk s))))).
      * intros χ Hχ; right; right; exact Hχ.
    + eapply p_eq; [|apply p_ax; right; left; reflexivity]. apply atv_ext.
      * apply ren_tms_ext; intros σ v. unfold wk. rewrite upr_vr. reflexivity.
      * intros τ z. unfold b1. apply upr_vl.
    + eapply p_eq; [|apply p_ax; left; reflexivity]. apply atv_ext.
      * apply ren_tms_ext; intros σ v. rewrite vsplit_vr. reflexivity.
      * intros τ z. unfold b2. rewrite vsplit_vl. reflexivity.
Qed.

(** Un graphe bon est vrai seulement de valeurs du domaine. *)
Lemma atv_D {Δ} s (Ξ : list (form2 Δ)) G (x : ren (A s) Δ) :
  MFun s Ξ G G -> prov2 Ξ (atv s G x) -> prov2 Ξ (Dv s x).
Proof.
  intros F H. apply (F Δ rid Ξ x x (ext_refl Ξ)); rewrite ren_tms_id; exact H.
Qed.

Section Singletons.

Context (Hper : per_ok) (s : Srt1) (Hs : s <> P1).

Lemma sing_rel {Δ} (Ξ : list (form2 Δ)) G (y : ren (A s) Δ) :
  prov2 Ξ (TotF s G) -> MFun s Ξ G G -> prov2 Ξ (atv s G y) -> RelG (ι s) Δ Ξ (sing s y) G.
Proof.
  intros Tt F H. apply RelG_iota_intro; [exact Hs| |exact Tt|].
  - apply (TotF_intro s _ _ y); [exact (atv_D s _ G y F H)|]. rewrite atv_sing. exact (atv_D s _ G y F H).
  - intros Δ' ρ Ξ' x z Hx H1 H2. rewrite ren_sing, atv_sing in H1.
    apply (p_trans Hper s Hs _ _ (fun τ z => ρ τ (y τ z))); [exact (p_sym Hper s Hs _ _ _ H1)|].
    apply (F Δ' ρ Ξ' _ z Hx); [|exact H2]. rewrite <- ren_atv. exact (p_ren _ _ _ _ H Hx).
Qed.

Lemma rel_sing {Δ} (Ξ : list (form2 Δ)) G (y : ren (A s) Δ) :
  prov2 Ξ (TotF s G) -> MFun s Ξ G G -> prov2 Ξ (atv s G y) -> RelG (ι s) Δ Ξ G (sing s y).
Proof.
  intros Tt F H. apply RelG_iota_intro; [exact Hs|exact Tt| |].
  - apply (TotF_intro s _ _ y); [exact (atv_D s _ G y F H)|]. rewrite atv_sing. exact (atv_D s _ G y F H).
  - intros Δ' ρ Ξ' x z Hx H1 H2. rewrite ren_sing, atv_sing in H2.
    apply (p_trans Hper s Hs _ _ (fun τ z => ρ τ (y τ z))); [|exact H2].
    apply (F Δ' ρ Ξ' x _ Hx); [exact H1|]. rewrite <- ren_atv. exact (p_ren _ _ _ _ H Hx).
Qed.

Lemma sing_sing {Δ} (Ξ : list (form2 Δ)) (x y : ren (A s) Δ) :
  prov2 Ξ (Evv s x y) -> RelG (ι s) Δ Ξ (sing s x) (sing s y).
Proof.
  intros E. pose proof (p_sym Hper s Hs _ _ _ E) as E'.
  apply RelG_iota_intro; [exact Hs| | |].
  - apply (TotF_intro s _ _ x); rewrite ?atv_sing; exact (p_trans Hper s Hs _ _ _ _ E E').
  - apply (TotF_intro s _ _ y); rewrite ?atv_sing; exact (p_trans Hper s Hs _ _ _ _ E' E).
  - intros Δ' ρ Ξ' u v Hx H1 H2. rewrite !ren_sing, !atv_sing in *.
    pose proof (p_ren _ _ _ _ E Hx) as Eρ. rewrite ren_Evv in Eρ.
    exact (p_trans Hper s Hs _ _ _ _ (p_sym Hper s Hs _ _ _ H1) (p_trans Hper s Hs _ _ _ _ Eρ H2)).
Qed.

End Singletons.

(** ** Graphes de sorte P1 appliqués *)

Definition appX {Δ} (B : ctx Srt2) (X : tm2 ((A P1 ++ B) ++ Δ) P2) (h : args2 Δ B) : form2 Δ :=
  happ (Spec (A P1 ++ B) P2) X (vcat (A P1) pv h).

Lemma rel_app {Δ} D (Ξ : list (form2 Δ)) (X X' : tms Sym2 Δ (gspec (Spec D P1)))
  {Δ'} (ρ : ren Δ Δ') Ξ' (h h' : args2 Δ' (map gspec D)) :
  RelG (Spec D P1) Δ Ξ X X' -> ext Ξ ρ Ξ' -> RelA D Ξ' h h' ->
  prov2 Ξ' (Iff (appX (map gspec D) (ren_tms X ρ) h) (appX (map gspec D) (ren_tms X' ρ) h')).
Proof.
  intros H Hx Hh. cbn [RelG] in H. specialize (H Δ' ρ Ξ' Hx h h' (proj2 (RelA_fix _ _ _ _) Hh)).
  apply RelV_P in H. rewrite !gapp_P in H. exact H.
Qed.


(** ** Obligations par symbole et par règle *)

Definition gab_ok1 {σ} (f : Sym1 σ) : Prop :=
  forall Δ (Ξ : list (form2 Δ)) (g g' : args2 Δ (map gspec (dom σ))),
    RelA (dom σ) Ξ g g' -> RelV (cod σ) Ξ (gab_inst f g) (gab_inst f g').

Lemma gab_ok_of : (forall σ (f : Sym1 σ), gab_ok1 f) -> gab_ok.
Proof. intros H σ f; apply H. Qed.

(** Utiliser une prémisse sans variable propre, dans le monde courant. *)
Lemma use_prem {Θ} (hyps : list (form1 Θ)) (goal : form1 Θ) {Δ} (Ξ : list (form2 Δ))
  (w : args2 Δ (map gspec Θ)) :
  (forall Δ' (ρ : ren Δ Δ') (Ξ' : list (form2 Δ')), ext Ξ ρ Ξ' ->
     forall e : args2 Δ' (map gspec (p_ext (prem hyps goal))), good (p_ext (prem hyps goal)) Ξ' e ->
     prov2 (Ξ' ++ map (fun h => ltrv h (genv_app (p_ext (prem hyps goal)) Θ) (vcat _ e (vren w ρ)))
                      (p_hyps (prem hyps goal)))
           (ltrv (p_goal (prem hyps goal)) (genv_app (p_ext (prem hyps goal)) Θ) (vcat _ e (vren w ρ)))) ->
  prov2 (Ξ ++ map (fun h => ltrv h (gid Θ) w) hyps) (ltrv goal (gid Θ) w).
Proof.
  intros H. specialize (H Δ rid Ξ (ext_refl Ξ) anil I). rewrite vren_id in H. exact H.
Qed.

Lemma use_prem0 {Θ} (goal : form1 Θ) {Δ} (Ξ : list (form2 Δ)) (w : args2 Δ (map gspec Θ)) :
  (forall Δ' (ρ : ren Δ Δ') (Ξ' : list (form2 Δ')), ext Ξ ρ Ξ' ->
     forall e : args2 Δ' (map gspec (p_ext (prem [] goal))), good (p_ext (prem [] goal)) Ξ' e ->
     prov2 (Ξ' ++ map (fun h => ltrv h (genv_app (p_ext (prem [] goal)) Θ) (vcat _ e (vren w ρ)))
                      (p_hyps (prem [] goal)))
           (ltrv (p_goal (prem [] goal)) (genv_app (p_ext (prem [] goal)) Θ) (vcat _ e (vren w ρ)))) ->
  prov2 Ξ (ltrv goal (gid Θ) w).
Proof. intros H. pose proof (use_prem [] goal Ξ w H) as H'. rewrite app_nil_r in H'. exact H'. Qed.

(** ** Raisonnements propositionnels dans L2 *)

Lemma p_wk1 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ φ -> prov2 (ψ :: Ξ) φ.
Proof. intros H; eapply p_weaken; [exact H|]; intros χ Hχ; right; exact Hχ. Qed.

Lemma p_iff_refl {Δ} (Ξ : list (form2 Δ)) φ : prov2 Ξ (Iff φ φ).
Proof. apply p_andI; apply p_impI, p_ax; left; reflexivity. Qed.

Lemma p_iff_sym {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (Iff φ ψ) -> prov2 Ξ (Iff ψ φ).
Proof. intros H; apply p_andI; [exact (p_andE2 _ _ _ H)|exact (p_andE1 _ _ _ H)]. Qed.

Lemma p_iff_trans {Δ} (Ξ : list (form2 Δ)) φ ψ χ :
  prov2 Ξ (Iff φ ψ) -> prov2 Ξ (Iff ψ χ) -> prov2 Ξ (Iff φ χ).
Proof.
  intros H1 H2; apply p_andI; apply p_impI.
  - apply (p_iff1 _ ψ); [exact (p_wk1 _ _ _ H2)|]. apply (p_iff1 _ φ); [exact (p_wk1 _ _ _ H1)|].
    apply p_ax; left; reflexivity.
  - apply (p_iff2 _ _ ψ); [exact (p_wk1 _ _ _ H1)|]. apply (p_iff2 _ _ χ); [exact (p_wk1 _ _ _ H2)|].
    apply p_ax; left; reflexivity.
Qed.

(** Congruence d'un connecteur binaire pour ⇔, dans les deux sens. *)
Definition bin_cong (c : Sym2 (Spec [ι P2; ι P2] P2)) : Prop :=
  forall Δ (Ξ : list (form2 Δ)) φ φ' ψ ψ',
    prov2 Ξ (Iff φ φ') -> prov2 Ξ (Iff ψ ψ') -> prov2 Ξ (Imp (Bin c φ ψ) (Bin c φ' ψ')).

Lemma bin_cong_iff c (Hc : bin_cong c) {Δ} (Ξ : list (form2 Δ)) φ φ' ψ ψ' :
  prov2 Ξ (Iff φ φ') -> prov2 Ξ (Iff ψ ψ') -> prov2 Ξ (Iff (Bin c φ ψ) (Bin c φ' ψ')).
Proof. intros H1 H2; apply p_andI; apply Hc; auto using p_iff_sym. Qed.

Lemma imp_cong : bin_cong c_imp.
Proof.
  intros Δ Ξ φ φ' ψ ψ' H1 H2. apply p_impI, p_impI.
  apply (p_iff1 _ ψ); [exact (p_wk1 _ _ _ (p_wk1 _ _ _ H2))|].
  apply (p_impE _ φ); [apply p_ax; right; left; reflexivity|].
  apply (p_iff2 _ _ φ'); [exact (p_wk1 _ _ _ (p_wk1 _ _ _ H1))|]. apply p_ax; left; reflexivity.
Qed.

Lemma and_cong : bin_cong c_and.
Proof.
  intros Δ Ξ φ φ' ψ ψ' H1 H2. apply p_impI.
  assert (H : prov2 (And φ ψ :: Ξ) (And φ ψ)) by (apply p_ax; left; reflexivity).
  apply p_andI.
  - exact (p_iff1 _ _ _ (p_wk1 _ _ _ H1) (p_andE1 _ _ _ H)).
  - exact (p_iff1 _ _ _ (p_wk1 _ _ _ H2) (p_andE2 _ _ _ H)).
Qed.

(** ** Les connecteurs : gabarits standard *)

(** La variable de graphe X d'un argument de sorte P1, appliquée. *)
Definition pgv {B : ctx Srt2} (X : var B (gspec (ι P1))) : form2 (A P1 ++ B) :=
  @tvar _ Sym2 (A P1 ++ B) (gspec (ι P1)) (vr (A P1) X) (vcat (A P1) pv anil).

Definition appP {Δ} (X : tms Sym2 Δ (gspec (ι P1))) : form2 Δ := appX [] X anil.

Definition std_bin (c2 : Sym2 (Spec [ι P2; ι P2] P2)) : form2 (A P1 ++ map gspec [ι P1; ι P1]) :=
  Bin c2 (pgv (B := map gspec [ι P1; ι P1]) vz) (pgv (B := map gspec [ι P1; ι P1]) (vs vz)).

Lemma vsubst_pgv {B : ctx Srt2} (X : var B (gspec (ι P1))) {Δ} (a : args2 Δ (A P1)) (g : args2 Δ B) :
  vsubst (pgv X) (vcat (A P1) a g) = appP (aget X g).
Proof.
  unfold pgv, appP, appX. rewrite (vsubst_tvar (B := A P1 ++ []) (b := P2)), aget_vcat_r.
  f_equal. rewrite vsubst_args_vcomp, vcomp_vcat. f_equal. apply argsP_eq.
Qed.

Lemma appP_trtms {Γ} (φ : form1 Γ) {Δ} (g : args2 Δ (map gspec Γ)) :
  appP (vsubst_tms (trtms (σ := ι P1) φ (map gspec Γ) (gid Γ)) g) = ltrv φ (gid Γ) g.
Proof. exact (happ_trtms_P (D := []) φ (map gspec Γ) (gid Γ) g pv anil). Qed.

Lemma ltrv_mv {Γ} (x : var Γ (ι P1)) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (mv x) (gid Γ) g = appP (aget (vmapg x) g).
Proof. exact (ltrv_tvar_P (D := []) x anil g). Qed.

Lemma ltrv_var0 {Γ} (x : var Γ (ι P1)) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (var0 (Sym := Sym1) x) (gid Γ) g = appP (aget (vmapg x) g).
Proof. exact (ltrv_tvar_P (D := []) x anil g). Qed.

Lemma RelG_P_iff {Δ} (Ξ : list (form2 Δ)) X X' :
  RelG (ι P1) Δ Ξ X X' -> prov2 Ξ (Iff (appP X) (appP X')).
Proof.
  intros H. pose proof (rel_app [] Ξ X X' rid Ξ anil anil H (ext_refl Ξ) I) as H'.
  rewrite !ren_tms_id in H'. exact H'.
Qed.

Section BinConn.

Context (c1 : Sym1 (Spec [ι P1; ι P1] P1)) (c2 : Sym2 (Spec [ι P2; ι P2] P2)).
Hypothesis Gc : tl_gab T _ c1 = std_bin c2.

Lemma ltrv_bin {Γ} (φ ψ : form1 Γ) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (Bin c1 φ ψ) (gid Γ) g = Bin c2 (ltrv φ (gid Γ) g) (ltrv ψ (gid Γ) g).
Proof.
  unfold Bin at 1. rewrite ltrv_tsym_P, Gc. unfold std_bin. rewrite vsubst_Bin, !vsubst_pgv.
  rewrite <- !appP_trtms. reflexivity.
Qed.

Lemma bin_gab_ok : bin_cong c2 -> gab_ok1 c1.
Proof.
  intros Hc Δ Ξ g g' Hg. apply RelV_P. rewrite !gab_inst_P, Gc. unfold std_bin.
  rewrite !vsubst_Bin, !vsubst_pgv. destruct Hg as (H0 & H1 & _).
  apply (bin_cong_iff c2 Hc); apply RelG_P_iff; assumption.
Qed.

End BinConn.

Section CstConn.

Context (c1 : Sym1 (ι P1)) (c2 : Sym2 (ι P2)).
Hypothesis Gc : tl_gab T _ c1 = Cst c2.

Lemma ltrv_cst {Γ} {Δ} (g : args2 Δ (map gspec Γ)) : ltrv (Cst (Γ := Γ) c1) (gid Γ) g = Cst c2.
Proof. unfold Cst at 1. rewrite ltrv_tsym_P, Gc. reflexivity. Qed.

Lemma cst_gab_ok : gab_ok1 c1.
Proof. intros Δ Ξ g g' Hg. apply RelV_P. rewrite !gab_inst_P, Gc. apply p_iff_refl. Qed.

End CstConn.


(** ** Les connecteurs : obligations *)

Notation in1 := (or_introl eq_refl).
Notation in2 := (or_intror (or_introl eq_refl)).
Notation in3 := (or_intror (or_intror (or_introl eq_refl))).

Lemma incl_app_one {Δ} (Ξ : list (form2 Δ)) φ : incl (Ξ ++ [φ]) (φ :: Ξ).
Proof. intros χ Hχ. apply in_app_or in Hχ as [Hχ|[<-|[]]]; [right; exact Hχ|left; reflexivity]. Qed.

Section ImpConn.
Context {HI1 : @HasImp Srt1 Sym1 P1}.
Hypothesis Gimp : tl_gab T _ (@c_imp _ _ _ HI1) = std_bin c_imp.

Lemma imp_gab_ok : gab_ok1 (@c_imp _ _ _ HI1).
Proof. exact (bin_gab_ok _ _ Gimp imp_cong). Qed.

Lemma imp_rules_ok : forall i, rule_ok (@imp_rules _ Sym1 P1 HI1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [imp_rules d_concl d_prems d_ctx] in *; unfold Imp in *;
    rewrite ?(ltrv_bin _ _ Gimp).
  - pose proof (use_prem _ _ Ξ w (Hp _ in1)) as H. cbn [map] in H.
    apply p_impI. exact (p_weaken _ _ _ H (incl_app_one _ _)).
  - pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H1.
    pose proof (use_prem0 _ Ξ w (Hp _ in2)) as H2.
    rewrite (ltrv_bin _ _ Gimp) in H1. exact (p_impE _ _ _ H1 H2).
Qed.
End ImpConn.


Section AndConn.
Context {HA1 : @HasAnd Srt1 Sym1 P1}.
Hypothesis Gand : tl_gab T _ (@c_and _ _ _ HA1) = std_bin c_and.

Lemma and_gab_ok : gab_ok1 (@c_and _ _ _ HA1).
Proof. exact (bin_gab_ok _ _ Gand and_cong). Qed.

Lemma and_rules_ok : forall i, rule_ok (@and_rules _ Sym1 P1 HA1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [and_rules d_concl d_prems d_ctx] in *; unfold And in *;
    rewrite ?(ltrv_bin _ _ Gand).
  - pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H1. pose proof (use_prem0 _ Ξ w (Hp _ in2)) as H2.
    exact (p_andI _ _ _ H1 H2).
  - pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H. rewrite (ltrv_bin _ _ Gand) in H.
    exact (p_andE1 _ _ _ H).
  - pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H. rewrite (ltrv_bin _ _ Gand) in H.
    exact (p_andE2 _ _ _ H).
Qed.
End AndConn.

Section OrConn.
Context {HO1 : @HasOr Srt1 Sym1 P1} {HO2 : @HasOr Srt2 Sym2 P2}.
Context {IO : @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) or_idx (l_rules Sym2 L2) (@or_rules Srt2 Sym2 P2 HO2)}.
Hypothesis Gor : tl_gab T _ (@c_or _ _ _ HO1) = std_bin c_or.

Lemma p_orI1 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ φ -> prov2 Ξ (Or φ ψ).
Proof. apply (@or_I1 _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HO2 IO). Qed.
Lemma p_orI2 {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ ψ -> prov2 Ξ (Or φ ψ).
Proof. apply (@or_I2 _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HO2 IO). Qed.
Lemma p_orE {Δ} (Ξ : list (form2 Δ)) φ ψ χ :
  prov2 Ξ (Or φ ψ) -> prov2 (φ :: Ξ) χ -> prov2 (ψ :: Ξ) χ -> prov2 Ξ χ.
Proof. apply (@or_E _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HO2 IO). Qed.

Lemma or_cong : bin_cong c_or.
Proof.
  intros Δ Ξ φ φ' ψ ψ' H1 H2. apply p_impI. apply (p_orE _ φ ψ); [apply p_ax; left; reflexivity|..].
  - apply p_orI1. apply (p_iff1 _ φ); [exact (p_wk1 _ _ _ (p_wk1 _ _ _ H1))|apply p_ax; left; reflexivity].
  - apply p_orI2. apply (p_iff1 _ ψ); [exact (p_wk1 _ _ _ (p_wk1 _ _ _ H2))|apply p_ax; left; reflexivity].
Qed.

Lemma or_gab_ok : gab_ok1 (@c_or _ _ _ HO1).
Proof. exact (bin_gab_ok _ _ Gor or_cong). Qed.

Lemma or_rules_ok : forall i, rule_ok (@or_rules _ Sym1 P1 HO1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [or_rules d_concl d_prems d_ctx] in *; unfold Or in *;
    rewrite ?(ltrv_bin _ _ Gor).
  - exact (p_orI1 _ _ _ (use_prem0 _ Ξ w (Hp _ in1))).
  - exact (p_orI2 _ _ _ (use_prem0 _ Ξ w (Hp _ in1))).
  - pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H1. rewrite (ltrv_bin _ _ Gor) in H1.
    pose proof (use_prem _ _ Ξ w (Hp _ in2)) as H2. pose proof (use_prem _ _ Ξ w (Hp _ in3)) as H3.
    cbn [map] in H2, H3.
    exact (p_orE _ _ _ _ H1 (p_weaken _ _ _ H2 (incl_app_one _ _)) (p_weaken _ _ _ H3 (incl_app_one _ _))).
Qed.
End OrConn.

Section TopConn.
Context {HT1 : @HasTop Srt1 Sym1 P1}.
Context {IT : @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) top_idx (l_rules Sym2 L2) (@top_rules Srt2 Sym2 P2 HT)}.
Hypothesis Gtop : tl_gab T _ (@c_top _ _ _ HT1) = Cst c_top.

Lemma top_gab_ok : gab_ok1 (@c_top _ _ _ HT1).
Proof. exact (cst_gab_ok _ _ Gtop). Qed.

Lemma top_rules_ok : forall i, rule_ok (@top_rules _ Sym1 P1 HT1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [top_rules d_concl d_prems d_ctx] in *; unfold Top in *.
  rewrite (ltrv_cst _ _ Gtop). apply (@top_I _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HT IT).
Qed.
End TopConn.

Section BotConn.
Context {HB1 : @HasBot Srt1 Sym1 P1} {HB2 : @HasBot Srt2 Sym2 P2}.
Context {IB : @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) bot_idx (l_rules Sym2 L2) (@bot_rules Srt2 Sym2 P2 HB2)}.
Hypothesis Gbot : tl_gab T _ (@c_bot _ _ _ HB1) = Cst c_bot.

Lemma bot_gab_ok : gab_ok1 (@c_bot _ _ _ HB1).
Proof. exact (cst_gab_ok _ _ Gbot). Qed.

Lemma bot_rules_ok : forall i, rule_ok (@bot_rules _ Sym1 P1 HB1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [bot_rules d_concl d_prems d_ctx] in *.
  pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H. unfold Bot in H. rewrite (ltrv_cst _ _ Gbot) in H.
  apply (@bot_E _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HB2 IB), H.
Qed.

Section EmConn.
Context {HI1 : @HasImp Srt1 Sym1 P1} {HO1 : @HasOr Srt1 Sym1 P1} {HO2 : @HasOr Srt2 Sym2 P2}.
Context {IE : @Includes Srt2 Sym2 P2 (l_idx Sym2 L2) em_idx (l_rules Sym2 L2) (@em_rules Srt2 Sym2 P2 HI HB2 HO2)}.
Hypothesis Gimp : tl_gab T _ (@c_imp _ _ _ HI1) = std_bin c_imp.
Hypothesis Gor : tl_gab T _ (@c_or _ _ _ HO1) = std_bin c_or.

Lemma em_rules_ok : forall i, rule_ok (@em_rules _ Sym1 P1 HI1 HB1 HO1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [em_rules d_concl d_prems d_ctx] in *. unfold Or, Neg, Imp, Bot.
  rewrite (ltrv_bin _ _ Gor), (ltrv_bin _ _ Gimp), (ltrv_cst _ _ Gbot).
  apply (@excluded_middle _ Sym2 (l_calc Sym2 L2) P2 _ (l_rules Sym2 L2) HI HB2 HO2 IE).
Qed.
End EmConn.
End BotConn.


(** ** Substitution et renommage des formules de L2 *)

Lemma vup_cons_eq (τ : spec Srt2) (Λ : ctx Srt2) {Γ Δ} (v : vec Sym2 Γ Δ) :
  vup [τ] (vup Λ v) = vup (τ :: Λ) v.
Proof.
  apply vec_ext; intros σ x. revert σ x. refine (var_inv _ _ _); [reflexivity|].
  intros σ y. unfold vget, vup. cbn [vcat etas aget ahd atl app].
  unfold vren at 1. rewrite aget_vmap. vcase y.
  - rewrite !aget_vcat_l, !aget_etas, eta_ren. reflexivity.
  - rewrite !aget_vcat_r. unfold vren. rewrite !aget_vmap, ren_tms_ren. apply ren_tms_ext; reflexivity.
Qed.

Lemma vsubst_All1 k {Γ Δ} (φ : form2 (ι (projT1 k) :: Γ)) (v : vec Sym2 Γ Δ) :
  vsubst (All1 k φ) v = All1 k (vsubst φ (vup [ι (projT1 k)] v)).
Proof.
  transitivity (All1 k (vsubst_tms (σ := Spec [ι (projT1 k)] P2) φ v)); [reflexivity|].
  f_equal. exact (vsubst_tms_vup (σ := Spec [ι (projT1 k)] P2) φ v).
Qed.

Lemma vsubst_Ex1 k {Γ Δ} (φ : form2 (ι (projT1 k) :: Γ)) (v : vec Sym2 Γ Δ) :
  vsubst (Ex1 k φ) v = Ex1 k (vsubst φ (vup [ι (projT1 k)] v)).
Proof.
  transitivity (Ex1 k (vsubst_tms (σ := Spec [ι (projT1 k)] P2) φ v)); [reflexivity|].
  f_equal. exact (vsubst_tms_vup (σ := Spec [ι (projT1 k)] P2) φ v).
Qed.

Lemma vsubst_Alls K {Γ Δ} (φ : form2 (blk K ++ Γ)) (v : vec Sym2 Γ Δ) :
  vsubst (Alls K φ) v = Alls K (vsubst φ (vup (blk K) v)).
Proof.
  revert Γ Δ φ v; induction K as [|k K IH]; intros Γ Δ φ v; cbn [Alls blk map].
  - rewrite vup_nil. reflexivity.
  - rewrite IH, vsubst_All1, vup_cons_eq. reflexivity.
Qed.

Lemma vsubst_Exs K {Γ Δ} (φ : form2 (blk K ++ Γ)) (v : vec Sym2 Γ Δ) :
  vsubst (Exs K φ) v = Exs K (vsubst φ (vup (blk K) v)).
Proof.
  revert Γ Δ φ v; induction K as [|k K IH]; intros Γ Δ φ v; cbn [Exs blk map].
  - rewrite vup_nil. reflexivity.
  - rewrite IH, vsubst_Ex1, vup_cons_eq. reflexivity.
Qed.

Lemma vsubst_Evv {Δ} s (x y : ren (A s) Δ) {Δ'} (U : vec Sym2 Δ Δ') (x' y' : ren (A s) Δ') :
  (forall τ z, aget (x τ z) U = eta τ (x' τ z)) -> (forall τ z, aget (y τ z) U = eta τ (y' τ z)) ->
  vsubst (Evv s x y) U = Evv s x' y'.
Proof.
  intros Hx Hy. unfold Evv. rewrite vsubst_vsubst. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vcomp. unfold vals. vcase v.
  - rewrite !aget_vcat_l, !aget_etas, vsubst_eta, Hx. reflexivity.
  - rewrite !aget_vcat_r, !aget_etas, vsubst_eta, Hy. reflexivity.
Qed.

Lemma ren_appX {Δ} (B : ctx Srt2) (X : tm2 ((A P1 ++ B) ++ Δ) P2) (h : args2 Δ B) {Δ'} (ξ : ren Δ Δ') :
  ren_tm (appX B X h) ξ = appX B (ren_tm X (upr (A P1 ++ B) ξ)) (vren h ξ).
Proof.
  unfold appX. rewrite !happ_vsubst. cbn [dom]. rewrite ren_vsubst, vsubst_ren. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vpre. unfold vren at 1. rewrite aget_vmap.
  vcase v; vsimp.
  - rewrite !aget_vcat_l. vcase z; [killP|]. rewrite !aget_vcat_r. unfold vren. rewrite aget_vmap. reflexivity.
  - rewrite !aget_vcat_r, !aget_vid, eta_ren. reflexivity.
Qed.

(** Une métavariable de spécification [ι s] → P1 appliquée à une métavariable de sorte s. *)
Lemma ltrv_app1 s {Θ} (x : var Θ (Spec [ι s] P1)) (y : var Θ (ι s)) {Δ} (w : args2 Δ (map gspec Θ)) :
  ltrv (app1 (Sym := Sym1) (P := P1) x (var0 y)) (gid Θ) w
  = appX [gspec (ι s)] (aget (vmapg x) w) (@acons _ Sym2 Δ (gspec (ι s)) _ (aget (vmapg y) w) anil).
Proof.
  unfold app1. rewrite (ltrv_tvar_P (D := [ι s])). unfold appX. f_equal. f_equal.
  unfold trvec. rewrite tra_acons. cbn [vcomp vmap map ahd atl]. f_equal.
  change (var0 (Sym := Sym1) y) with (eta (Sym := Sym1) (ι s) y).
  rewrite trtms_eta, vsubst_eta. reflexivity.
Qed.

Lemma ltrv_eta1 s {Θ} (x : var Θ (Spec [ι s] P1)) {Δ} (G : tms Sym2 Δ (gspec (ι s)))
  (V : args2 Δ (map gspec Θ)) :
  ltrv (Γ := ι s :: Θ) (eta (Sym := Sym1) (Spec [ι s] P1) x) (gid (ι s :: Θ)) (@acons _ Sym2 Δ (gspec (ι s)) _ G V)
  = appX [gspec (ι s)] (aget (vmapg x) V) (@acons _ Sym2 Δ (gspec (ι s)) _ G anil).
Proof. exact (ltrv_app1 s (vs x) vz (@acons _ Sym2 Δ (gspec (ι s)) _ G V)). Qed.

Lemma genv_app_cons s' {Θ} {Δ} (G : tms Sym2 Δ (gspec (ι s'))) (V : args2 Δ (map gspec Θ)) σ
  (x : var ([ι s'] ++ Θ) σ) :
  aget (genv_app [ι s'] Θ σ x) (vcat _ (@acons _ Sym2 Δ (gspec (ι s')) _ G anil) V)
  = aget (gid (ι s' :: Θ) σ x) (@acons _ Sym2 Δ (gspec (ι s')) _ G V).
Proof. revert σ x. refine (var_inv _ _ _); reflexivity. Qed.


(** ** Les quantificateurs : ∀x. D(x) ⇒ φ, ∃x. D(x) ∧ φ *)

Section Quantifiers.

Context (Hper : per_ok) (s : Srt1) (Hs : s <> P1).

Local Notation σφ := (Spec [ι s] P1).
Local Notation gs := (gspec (ι s)).
Local Notation K := (vblk s).

Lemma ren_upr_wk_catr {Δ} (χ : form2 (A s ++ Δ)) :
  ren_tm (ren_tm χ (upr (blk K) (wk (blk K)))) (catr (K := K) b1) = χ.
Proof.
  rewrite ren_ren. etransitivity; [|apply ren_id]. apply ren_ext; intros τ v. unfold rcomp.
  vcase v; change (A s) with (blk K) in *; unfold wk, b1;
    repeat rewrite ?upr_vl, ?upr_vr, ?catr_vl, ?catr_vr; reflexivity.
Qed.

Lemma alls_b1 {Δ} (Ξ : list (form2 Δ)) (χ : form2 (A s ++ Δ)) Ξ1 :
  prov2 Ξ (Alls K χ) -> incl (map (fun ψ => ren_tm ψ (wk (A s))) Ξ) Ξ1 -> prov2 Ξ1 χ.
Proof.
  intros H Hi. pose proof (p_ren _ _ (wk (A s)) Ξ1 H Hi) as H'. rewrite ren_Alls in H'.
  apply (p_AllsE K _ _ b1) in H'. rewrite ren_upr_wk_catr in H'. exact H'.
Qed.

Lemma exs_b1 {Δ} (Ξ1 : list (form2 (A s ++ Δ))) (χ : form2 (A s ++ Δ)) :
  prov2 Ξ1 χ -> prov2 Ξ1 (ren_tm (Exs K χ) (wk (A s))).
Proof.
  intros H. rewrite ren_Exs. apply (p_ExsI K _ _ b1). rewrite ren_upr_wk_catr. exact H.
Qed.

Lemma incl_map_wk {Δ} (Ξ : list (form2 Δ)) φ (Ξ0 : list (form2 (A s ++ Δ))) :
  incl (map (fun ψ => ren_tm ψ (wk (A s))) Ξ) (Ξ0 ++ map (fun ψ => ren_tm ψ (wk (A s))) (φ :: Ξ)).
Proof. intros χ Hχ. apply in_or_app; right; right; exact Hχ. Qed.

(** ∀ et ∃ relativisés sont des congruences pour ⇔. *)
Lemma all_cong {Δ} (Ξ : list (form2 Δ)) (P P' : form2 (A s ++ Δ)) :
  prov2 (Dv s b1 :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ) (Iff P P') ->
  prov2 Ξ (Imp (Alls K (Imp (Dv s b1) P)) (Alls K (Imp (Dv s b1) P'))).
Proof.
  intros H. apply p_impI, p_AllsI, p_impI.
  assert (H1 : prov2 (Dv s b1 :: map (fun ψ => ren_tm ψ (wk (A s))) (Alls K (Imp (Dv s b1) P) :: Ξ))
                     (Imp (Dv s b1) P)).
  { apply (alls_b1 (Alls K (Imp (Dv s b1) P) :: Ξ)); [apply p_ax; left; reflexivity|].
    intros χ Hχ; right; exact Hχ. }
  apply (p_iff1 _ P); [|exact (p_impE _ _ _ H1 ltac:(apply p_ax; left; reflexivity))].
  eapply p_weaken; [exact H|]. intros χ [<-|Hχ]; [left; reflexivity|right; right; exact Hχ].
Qed.

Lemma ex_cong {Δ} (Ξ : list (form2 Δ)) (P P' : form2 (A s ++ Δ)) :
  prov2 (Dv s b1 :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ) (Iff P P') ->
  prov2 Ξ (Imp (Exs K (And (Dv s b1) P)) (Exs K (And (Dv s b1) P'))).
Proof.
  intros H. apply p_impI. apply (p_ExsE K _ (And (Dv s b1) P)); [apply p_ax; left; reflexivity|].
  apply exs_b1.
  assert (H0 : prov2 (And (Dv s b1) P :: map (fun ψ => ren_tm ψ (wk (blk K))) (Exs K (And (Dv s b1) P) :: Ξ))
                     (And (Dv s b1) P)) by (apply p_ax; left; reflexivity).
  apply p_andI; [exact (p_andE1 _ _ _ H0)|].
  apply (p_iff1 _ P); [|exact (p_andE2 _ _ _ H0)].
  apply (p_cut _ (Dv s b1)); [exact (p_andE1 _ _ _ H0)|].
  eapply p_weaken; [exact H|]. intros χ [<-|Hχ]; [left; reflexivity|right; right; right; exact Hχ].
Qed.

Lemma Iff_of {Δ} (Ξ : list (form2 Δ)) φ ψ : prov2 Ξ (Imp φ ψ) -> prov2 Ξ (Imp ψ φ) -> prov2 Ξ (Iff φ ψ).
Proof. apply p_andI. Qed.

(** Le monde des valeurs b1, sous l'hypothèse D(b1), et le singleton de b1. *)
Lemma sing_b1_good {Δ} (Ξ : list (form2 (A s ++ Δ))) :
  In (Dv s b1) Ξ -> RelA [ι s] Ξ (@acons _ Sym2 _ gs _ (sing s b1) anil) (@acons _ Sym2 _ gs _ (sing s b1) anil).
Proof. intros H. split; [apply (sing_sing Hper s Hs); apply p_ax, H|exact I]. Qed.

Lemma ext_wk_cons {Δ} (Ξ : list (form2 Δ)) φ : ext Ξ (wk (A s)) (φ :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ).
Proof. intros χ Hχ; right; exact Hχ. Qed.

Lemma qnt_iff {Δ} (Ξ : list (form2 Δ)) (X X' : tms Sym2 Δ (gspec σφ)) :
  RelG σφ Δ Ξ X X' ->
  prov2 (Dv s b1 :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ)
    (Iff (appX [gs] (ren_tms X (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))
         (appX [gs] (ren_tms X' (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))).
Proof. intros H. apply (rel_app [ι s] Ξ X X' _ _ _ _ H (ext_wk_cons Ξ _)), sing_b1_good. left; reflexivity. Qed.

(** ∀E et ∃I pour les graphes : un graphe bon de sorte s est relié au
    singleton de ses valeurs. *)
Lemma qnt_elim {Δ} (Ξ : list (form2 Δ)) (X : tms Sym2 Δ (gspec σφ)) (G : tms Sym2 Δ gs) :
  RelG σφ Δ Ξ X X -> RelG (ι s) Δ Ξ G G ->
  prov2 Ξ (Alls K (Imp (Dv s b1) (appX [gs] (ren_tms X (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil)))) ->
  prov2 Ξ (appX [gs] X (@acons _ Sym2 _ gs _ G anil)).
Proof.
  intros HX HG H. destruct (RelG_iota_elim s Hs _ _ _ HG) as (TG & _ & FG).
  apply (TotF_elim s _ G _ TG).
  set (Ξ1 := And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1) :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ).
  assert (H0 : prov2 Ξ1 (And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1))) by (apply p_ax; left; reflexivity).
  assert (Hx : ext Ξ (wk (A s)) Ξ1) by apply ext_wk_cons.
  assert (H1 : prov2 Ξ1 (Imp (Dv s b1) (appX [gs] (ren_tms X (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))))
    by (apply (alls_b1 Ξ); [exact H|exact Hx]).
  pose proof (p_impE _ _ _ H1 (p_andE1 _ _ _ H0)) as H2.
  assert (HR : RelA [ι s] Ξ1 (@acons _ Sym2 _ gs _ (sing s b1) anil)
                 (@acons _ Sym2 _ gs _ (ren_tms G (wk (A s))) anil)).
  { split; [|exact I]. apply (sing_rel Hper s Hs).
    - exact (TotF_ren s _ _ _ _ TG Hx).
    - exact (MFun_ren s _ _ _ _ _ FG Hx).
    - exact (p_andE2 _ _ _ H0). }
  pose proof (p_iff1 _ _ _ (rel_app [ι s] Ξ X X _ _ _ _ HX Hx HR) H2) as H3.
  rewrite ren_appX. exact H3.
Qed.

Lemma qnt_intro {Δ} (Ξ : list (form2 Δ)) (X : tms Sym2 Δ (gspec σφ)) (G : tms Sym2 Δ gs) :
  RelG σφ Δ Ξ X X -> RelG (ι s) Δ Ξ G G ->
  prov2 Ξ (appX [gs] X (@acons _ Sym2 _ gs _ G anil)) ->
  prov2 Ξ (Exs K (And (Dv s b1) (appX [gs] (ren_tms X (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil)))).
Proof.
  intros HX HG H. destruct (RelG_iota_elim s Hs _ _ _ HG) as (TG & _ & FG).
  apply (TotF_elim s _ G _ TG), exs_b1.
  set (Ξ1 := And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1) :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ).
  assert (H0 : prov2 Ξ1 (And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1))) by (apply p_ax; left; reflexivity).
  assert (Hx : ext Ξ (wk (A s)) Ξ1) by apply ext_wk_cons.
  pose proof (p_ren _ _ _ _ H Hx) as H1. rewrite ren_appX in H1.
  assert (HR : RelA [ι s] Ξ1 (@acons _ Sym2 _ gs _ (sing s b1) anil)
                 (@acons _ Sym2 _ gs _ (ren_tms G (wk (A s))) anil)).
  { split; [|exact I]. apply (sing_rel Hper s Hs).
    - exact (TotF_ren s _ _ _ _ TG Hx).
    - exact (MFun_ren s _ _ _ _ _ FG Hx).
    - exact (p_andE2 _ _ _ H0). }
  apply p_andI; [exact (p_andE1 _ _ _ H0)|].
  exact (p_iff2 _ _ _ (rel_app [ι s] Ξ X X _ _ _ _ HX Hx HR) H1).
Qed.

(** Les gabarits. *)
Definition qgv {B : ctx Srt2} (X : var B (gspec σφ)) : form2 (A s ++ (A P1 ++ B)) :=
  @tvar _ Sym2 _ (gspec σφ) (vr (A s) (vr (A P1) X))
    (vcat (A P1) pv (@acons _ Sym2 _ gs [] (sing s b1) anil)).

Definition gab_all : form2 (A P1 ++ map gspec [σφ]) :=
  Alls K (Imp (Dv s b1) (qgv (B := map gspec [σφ]) vz)).

Definition gab_ex : form2 (A P1 ++ map gspec [σφ]) :=
  Exs K (And (Dv s b1) (qgv (B := map gspec [σφ]) vz)).

Lemma vsubst_qgv {B : ctx Srt2} (X : var B (gspec σφ)) {Δ} (a : args2 Δ (A P1)) (g : args2 Δ B) :
  vsubst (qgv X) (vup (A s) (vcat (A P1) a g))
  = appX [gs] (ren_tms (aget X g) (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil).
Proof.
  unfold qgv, appX. rewrite (vsubst_tvar (B := A P1 ++ [gs]) (b := P2)). f_equal.
  - unfold vup. rewrite aget_vcat_r. unfold vren. rewrite aget_vmap, aget_vcat_r. reflexivity.
  - rewrite vsubst_args_vcomp, vcomp_vcat. f_equal; [apply argsP_eq|]. cbn [vcomp vmap ahd atl]. f_equal.
    apply vsubst_sing. intros τ z. unfold vup, b1. rewrite aget_vcat_l, aget_etas. reflexivity.
Qed.

Lemma vsubst_Dv_b1 {Δ Γ} (W : vec Sym2 Γ Δ) :
  vsubst (Dv s (b1 (Δ := Γ))) (vup (A s) W) = Dv s b1.
Proof. apply vsubst_Evv; intros τ z; unfold vup, b1; rewrite aget_vcat_l, aget_etas; reflexivity. Qed.

Lemma gabP_all {Δ} (a : args2 Δ (A P1)) (X : tms Sym2 Δ (gspec σφ)) :
  vsubst gab_all (vcat (A P1) a (@acons _ Sym2 _ (gspec σφ) _ X anil))
  = Alls K (Imp (Dv s b1) (appX [gs] (ren_tms X (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))).
Proof. unfold gab_all. rewrite vsubst_Alls. unfold Imp. rewrite vsubst_Bin, vsubst_Dv_b1, vsubst_qgv. reflexivity. Qed.

Lemma gabP_ex {Δ} (a : args2 Δ (A P1)) (X : tms Sym2 Δ (gspec σφ)) :
  vsubst gab_ex (vcat (A P1) a (@acons _ Sym2 _ (gspec σφ) _ X anil))
  = Exs K (And (Dv s b1) (appX [gs] (ren_tms X (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))).
Proof. unfold gab_ex. rewrite vsubst_Exs. unfold And. rewrite vsubst_Bin, vsubst_Dv_b1, vsubst_qgv. reflexivity. Qed.

Section All.
Context {HF1 : @HasForall Srt1 Sym1 P1 s}.
Hypothesis Gall : tl_gab T _ (@c_all _ _ _ _ HF1) = gab_all.

Lemma ltrv_all {Γ} (φ : form1 (ι s :: Γ)) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (All s φ) (gid Γ) g
  = Alls K (Imp (Dv s b1) (ltrv φ (gid (ι s :: Γ)) (@acons _ Sym2 _ gs _ (sing s b1) (vren g (wk (A s)))))).
Proof.
  unfold All, Qnt. rewrite ltrv_tsym_P, Gall. unfold trvec. rewrite tra_acons. cbn [vcomp vmap map ahd atl].
  rewrite gabP_all, ren_vsubst_tms. unfold appX.
  rewrite (happ_trtms_P (D := [ι s]) φ). f_equal. f_equal.
  apply ltrv_canon. apply genv_app_cons.
Qed.

Lemma all_gab_ok : gab_ok1 (@c_all _ _ _ _ HF1).
Proof.
  intros Δ Ξ g g' Hg. apply RelV_P. rewrite !gab_inst_P, Gall.
  rewrite (args_eta (σ := gspec σφ) (Θ := []) g), (args_eta (σ := gspec σφ) (Θ := []) g'),
    (args_nil (atl g)), (args_nil (atl g')), !gabP_all.
  destruct Hg as [HX _]. apply Iff_of; apply all_cong.
  - exact (qnt_iff _ _ _ HX).
  - apply p_iff_sym. exact (qnt_iff _ _ _ HX).
Qed.

Lemma all_rules_ok : forall i, rule_ok (@all_rules _ Sym1 P1 s HF1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [all_rules mkr d_concl d_prems d_ctx] in *.
  - rewrite ltrv_all. apply p_AllsI, p_impI.
    specialize (Hp _ in1 (A s ++ Δ) (wk (A s)) (Dv s b1 :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ)
                 (ext_wk_cons Ξ (Dv s b1))
                 (@acons _ Sym2 _ gs _ (sing s b1) anil) (sing_b1_good (Dv s b1 :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ) (or_introl eq_refl))).
    cbn [p_hyps p_goal p_ext premx map] in Hp. rewrite app_nil_r in Hp.
    eapply p_eq; [|exact Hp]. apply ltrv_canon. apply genv_app_cons.
  - unfold good in Hw; cbn [RelA map] in Hw; destruct Hw as (HX & HG & _).
    pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H. rewrite ltrv_all, ltrv_eta1 in H.
    rewrite ltrv_app1. apply qnt_elim; [exact HX|exact HG|].
    unfold vren in H. cbn [aget vmapg] in H |- *. exact H.
Qed.
End All.

Section Ex.
Context {HE1 : @HasExists Srt1 Sym1 P1 s}.
Hypothesis Gex : tl_gab T _ (@c_ex _ _ _ _ HE1) = gab_ex.

Lemma ltrv_ex {Γ} (φ : form1 (ι s :: Γ)) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (Ex s φ) (gid Γ) g
  = Exs K (And (Dv s b1) (ltrv φ (gid (ι s :: Γ)) (@acons _ Sym2 _ gs _ (sing s b1) (vren g (wk (A s)))))).
Proof.
  unfold Ex, Qnt. rewrite ltrv_tsym_P, Gex. unfold trvec. rewrite tra_acons. cbn [vcomp vmap map ahd atl].
  rewrite gabP_ex, ren_vsubst_tms. unfold appX.
  rewrite (happ_trtms_P (D := [ι s]) φ). f_equal. f_equal.
  apply ltrv_canon. apply genv_app_cons.
Qed.

Lemma ex_gab_ok : gab_ok1 (@c_ex _ _ _ _ HE1).
Proof.
  intros Δ Ξ g g' Hg. apply RelV_P. rewrite !gab_inst_P, Gex.
  rewrite (args_eta (σ := gspec σφ) (Θ := []) g), (args_eta (σ := gspec σφ) (Θ := []) g'),
    (args_nil (atl g)), (args_nil (atl g')), !gabP_ex.
  destruct Hg as [HX _]. apply Iff_of; apply ex_cong.
  - exact (qnt_iff _ _ _ HX).
  - apply p_iff_sym. exact (qnt_iff _ _ _ HX).
Qed.

Lemma ex_rules_ok : forall i, rule_ok (@ex_rules _ Sym1 P1 s HE1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [ex_rules mkr d_concl d_prems d_ctx] in *.
  - unfold good in Hw; cbn [RelA map] in Hw; destruct Hw as (HX & HG & _).
    pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H. rewrite ltrv_app1 in H.
    rewrite ltrv_ex, ltrv_eta1. unfold vren. cbn [aget vmapg]. exact (qnt_intro _ _ _ HX HG H).
  - unfold good in Hw; cbn [RelA map] in Hw; destruct Hw as (HX & _ & _).
    pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H1. rewrite ltrv_ex, ltrv_eta1 in H1.
    unfold vren in H1. cbn [aget vmapg] in H1.
    apply (p_ExsE K _ _ _ H1).
    set (Ξ1 := And (Dv s b1) (appX [gs] (ren_tms (aget vz w) (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))
               :: map (fun ψ => ren_tm ψ (wk (blk K))) Ξ).
    assert (H0 : prov2 Ξ1 (And (Dv s b1) (appX [gs] (ren_tms (aget vz w) (wk (A s))) (@acons _ Sym2 _ gs _ (sing s b1) anil))))
      by (apply p_ax; left; reflexivity).
    specialize (Hp _ in2 (A s ++ Δ) (wk (A s)) Ξ1 (ext_wk_cons Ξ _)
                 (@acons _ Sym2 _ gs _ (sing s b1) anil)
                 (conj (sing_sing Hper s Hs _ _ _ (p_andE1 _ _ _ H0)) I)).
    cbn [p_hyps p_goal p_ext premx map] in Hp.
    rewrite (ltrv_canon _ _ _ _ _ (gid (ι s :: [σφ; ι P1])) (@acons _ Sym2 _ gs _ (sing s b1) (vren w (wk (A s))))
               (genv_app_cons s _ _)) in Hp.
    rewrite (ltrv_canon _ _ _ _ _ (gid (ι s :: [σφ; ι P1]))
               (@acons _ Sym2 _ gs _ (sing s b1) (vren w (wk (A s)))) (genv_app_cons s _ _)) in Hp.
    rewrite ltrv_eta1, ltrv_var0 in Hp. rewrite ltrv_var0.
    unfold appP. rewrite ren_appX.
    apply (p_cut _ _ _ (p_andE2 _ _ _ H0)). eapply p_weaken; [exact Hp|].
    + intros χ Hχ. apply in_app_or in Hχ as [Hχ|[<-|[]]]; [right; exact Hχ|left].
      unfold vren. cbn [aget vmapg]. reflexivity.
Qed.
End Ex.

End Quantifiers.


(** ** L'égalité : ∃x⃗ y⃗. t(x⃗) ∧ u(y⃗) ∧ E(x⃗, y⃗) *)

Section Equality.

Context (Hper : per_ok) (s : Srt1) (Hs : s <> P1).

Local Notation gs := (gspec (ι s)).
Local Notation K := (vblk s).

Definition wk2 {Δ} : ren Δ (A s ++ (A s ++ Δ)) := fun σ v => vr (A s) (vr (A s) v).

Definition cat2 {Δ} (x y : ren (A s) Δ) : ren (A s ++ (A s ++ Δ)) Δ :=
  fun σ v => match vsplit (A s) v with
             | inl z => y σ z
             | inr v' => match vsplit (A s) v' with inl z => x σ z | inr w => w end
             end.

(** Le corps : t vrai de x⃗ (bloc b2), u vrai de y⃗ (bloc b1), E(x⃗, y⃗). *)
Definition EqB {Δ} (G0 G1 : tms Sym2 Δ gs) : form2 (A s ++ (A s ++ Δ)) :=
  And (And (atv s (ren_tms G0 wk2) b2) (atv s (ren_tms G1 wk2) b1)) (Evv s b2 b1).

Definition EqF {Δ} (G0 G1 : tms Sym2 Δ gs) : form2 Δ := Exs K (Exs K (EqB G0 G1)).

Ltac rsimp := unfold wk2, cat2, b1, b2, b3, rcomp, wk; change (A s) with (blk K) in *;
  repeat rewrite ?upr_vl, ?upr_vr, ?vsplit_vl, ?vsplit_vr, ?catr_vl, ?catr_vr; reflexivity.

Lemma EqB_cat2 {Δ} (G0 G1 : tms Sym2 Δ gs) (x y : ren (A s) Δ) :
  ren_tm (EqB G0 G1) (cat2 x y) = And (And (atv s G0 x) (atv s G1 y)) (Evv s x y).
Proof.
  unfold EqB. rewrite !ren_And, !ren_atv, ren_Evv. f_equal; [f_equal|]; try (apply atv_ext);
    try (rewrite ren_tms_ren; etransitivity; [|apply ren_tms_id]; apply ren_tms_ext; intros σ v);
    try (intros τ z); try apply Evv_ext; intros; rsimp.
Qed.

Lemma ren_EqB {Δ} (G0 G1 : tms Sym2 Δ gs) {Δ'} (ξ : ren Δ Δ') :
  ren_tm (EqB G0 G1) (upr (A s) (upr (A s) ξ)) = EqB (ren_tms G0 ξ) (ren_tms G1 ξ).
Proof.
  unfold EqB. rewrite !ren_And, !ren_atv, ren_Evv. f_equal; [f_equal|]; try (apply atv_ext);
    try (rewrite !ren_tms_ren; apply ren_tms_ext; intros σ v);
    try (intros τ z); try apply Evv_ext; intros; rsimp.
Qed.

Lemma ren_EqF {Δ} (G0 G1 : tms Sym2 Δ gs) {Δ'} (ξ : ren Δ Δ') :
  ren_tm (EqF G0 G1) ξ = EqF (ren_tms G0 ξ) (ren_tms G1 ξ).
Proof.
  unfold EqF. rewrite ren_Exs, ren_Exs. f_equal. f_equal.
  rewrite <- ren_EqB. apply ren_ext; intros σ v. vcase v; change (A s) with (blk K) in *;
    [rewrite !upr_vl; reflexivity|]. vcase z; change (A s) with (blk K) in *;
    repeat rewrite ?upr_vl, ?upr_vr; reflexivity.
Qed.

Lemma EqF_intro {Δ} (Ξ : list (form2 Δ)) G0 G1 (x y : ren (A s) Δ) :
  prov2 Ξ (atv s G0 x) -> prov2 Ξ (atv s G1 y) -> prov2 Ξ (Evv s x y) -> prov2 Ξ (EqF G0 G1).
Proof.
  intros H0 H1 E. unfold EqF. apply (p_ExsI K _ _ x). rewrite ren_Exs. apply (p_ExsI K _ _ y).
  rewrite ren_ren. rewrite (ren_ext _ _ (cat2 x y)); [rewrite EqB_cat2; repeat apply p_andI; assumption|].
  intros σ v. unfold rcomp. vcase v; change (A s) with (blk K) in *; [rsimp|]. vcase z; rsimp.
Qed.

Lemma EqF_elim {Δ} (Ξ : list (form2 Δ)) G0 G1 (χ : form2 Δ) :
  prov2 Ξ (EqF G0 G1) ->
  prov2 (EqB G0 G1 :: map (fun ψ => ren_tm ψ wk2) Ξ) (ren_tm χ wk2) -> prov2 Ξ χ.
Proof.
  intros H1 H2. unfold EqF in H1. apply (p_ExsE K _ _ _ H1).
  apply (p_ExsE K _ (EqB G0 G1)); [apply p_ax; left; reflexivity|].
  eapply p_weaken; [eapply p_eq; [|exact H2]|].
  - rewrite ren_ren. apply ren_ext; reflexivity.
  - intros ψ [<-|Hψ]; [left; reflexivity|right]. apply in_map_iff in Hψ as [ψ0 [<- Hψ0]].
    apply in_map_iff. exists (ren_tm ψ0 (wk (blk K))). split; [rewrite ren_ren; apply ren_ext; reflexivity|].
    right. apply (in_map (fun ψ => ren_tm ψ (wk (blk K)))), Hψ0.
Qed.

Lemma EqB_parts {Δ} (Ξ : list (form2 (A s ++ (A s ++ Δ)))) G0 G1 :
  In (EqB G0 G1) Ξ ->
  prov2 Ξ (atv s (ren_tms G0 wk2) b2) /\ prov2 Ξ (atv s (ren_tms G1 wk2) b1) /\ prov2 Ξ (Evv s b2 b1).
Proof.
  intros H. pose proof (p_ax _ _ H) as H'. unfold EqB in H'.
  split; [|split]; [exact (p_andE1 _ _ _ (p_andE1 _ _ _ H'))|exact (p_andE2 _ _ _ (p_andE1 _ _ _ H'))
                   |exact (p_andE2 _ _ _ H')].
Qed.

Lemma ext_wk2 {Δ} (Ξ : list (form2 Δ)) φ : ext Ξ wk2 (φ :: map (fun ψ => ren_tm ψ wk2) Ξ).
Proof. intros χ Hχ; right; exact Hχ. Qed.

Lemma RelG_iota_sym {Δ} (Ξ : list (form2 Δ)) G G' : RelG (ι s) Δ Ξ G G' -> RelG (ι s) Δ Ξ G' G.
Proof.
  intros H. destruct (RelG_iota_elim s Hs _ _ _ H) as (T1 & T2 & F).
  apply RelG_iota_intro; [exact Hs|exact T2|exact T1|].
  intros Δ' ρ Ξ' x y Hx H1 H2. exact (p_sym Hper s Hs _ _ _ (F _ _ _ _ _ Hx H2 H1)).
Qed.

(** Le transport d'une égalité entre graphes reliés. *)
Lemma eq_transfer {Δ} (Ξ : list (form2 Δ)) G0 G0' G1 G1' :
  RelG (ι s) Δ Ξ G0 G0' -> RelG (ι s) Δ Ξ G1 G1' -> prov2 Ξ (EqF G0 G1) -> prov2 Ξ (EqF G0' G1').
Proof.
  intros R0 R1 H. apply (EqF_elim _ _ _ _ H). rewrite ren_EqF.
  set (Ξ2 := EqB G0 G1 :: map (fun ψ => ren_tm ψ wk2) Ξ).
  destruct (EqB_parts Ξ2 G0 G1 (or_introl eq_refl)) as (a0 & a1 & e).
  pose proof (RelG_mono _ _ _ _ _ _ R0 (ext_wk2 Ξ (EqB G0 G1))) as R0'.
  pose proof (RelG_mono _ _ _ _ _ _ R1 (ext_wk2 Ξ (EqB G0 G1))) as R1'.
  destruct (RelG_iota_elim s Hs _ _ _ R0') as (_ & T0 & F0).
  destruct (RelG_iota_elim s Hs _ _ _ R1') as (_ & T1 & F1).
  apply (TotF_elim s _ _ _ T0). rewrite ren_EqF.
  set (Ξ3 := And (Dv s b1) (atv s (ren_tms (ren_tms G0' wk2) (wk (A s))) b1)
             :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ2).
  assert (c : prov2 Ξ3 (And (Dv s b1) (atv s (ren_tms (ren_tms G0' wk2) (wk (A s))) b1)))
    by (apply p_ax; left; reflexivity).
  assert (Hx3 : ext Ξ2 (wk (A s)) Ξ3) by apply ext_wk_cons.
  assert (E1 : prov2 Ξ3 (Evv s (fun τ z => vr (A s) (b2 τ z)) b1)).
  { apply (F0 _ (wk (A s)) Ξ3 (fun τ z => vr (A s) (b2 τ z)) b1 Hx3); [|exact (p_andE2 _ _ _ c)].
    eapply p_eq; [|exact (p_ren _ _ _ _ a0 Hx3)]. rewrite ren_atv. reflexivity. }
  pose proof (TotF_ren s _ _ _ _ T1 Hx3) as T1'.
  apply (TotF_elim s _ _ _ T1'). rewrite ren_EqF.
  set (Ξ4 := And (Dv s b1) (atv s (ren_tms (ren_tms (ren_tms G1' wk2) (wk (A s))) (wk (A s))) b1)
             :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ3).
  assert (d : prov2 Ξ4 (And (Dv s b1) (atv s (ren_tms (ren_tms (ren_tms G1' wk2) (wk (A s))) (wk (A s))) b1)))
    by (apply p_ax; left; reflexivity).
  assert (Hx4 : ext Ξ3 (wk (A s)) Ξ4) by apply ext_wk_cons.
  assert (E2 : prov2 Ξ4 (Evv s (fun τ z => vr (A s) (vr (A s) (b1 τ z))) b1)).
  { apply (F1 _ (fun σ v => vr (A s) (vr (A s) v)) Ξ4 (fun τ z => vr (A s) (vr (A s) (b1 τ z))) b1
              (ext_trans _ _ _ _ _ Hx3 Hx4)).
    - eapply p_eq; [|exact (p_ren _ _ _ _ a1 (ext_trans _ _ _ _ _ Hx3 Hx4))]. rewrite ren_atv. reflexivity.
    - eapply p_eq; [|exact (p_andE2 _ _ _ d)]. apply atv_ext; [rewrite ren_tms_ren; reflexivity|reflexivity]. }
  apply (EqF_intro _ _ _ (fun τ z => vr (A s) (b1 τ z)) b1).
  - eapply p_eq; [|exact (p_ren _ _ _ _ (p_andE2 _ _ _ c) Hx4)]. rewrite ren_atv. reflexivity.
  - exact (p_andE2 _ _ _ d).
  - pose proof (p_ren _ _ _ _ E1 Hx4) as E1'. rewrite ren_Evv in E1'.
    pose proof (p_ren _ _ _ _ e (ext_trans _ _ _ _ _ Hx3 Hx4)) as e'. rewrite ren_Evv in e'.
    exact (p_trans Hper s Hs _ _ _ _ (p_sym Hper s Hs _ _ _ E1') (p_trans Hper s Hs _ _ _ _ e' E2)).
Qed.

(** La réflexivité et le transport pour des graphes bons. *)
Lemma eq_refl_sem {Δ} (Ξ : list (form2 Δ)) G : RelG (ι s) Δ Ξ G G -> prov2 Ξ (EqF G G).
Proof.
  intros R. destruct (RelG_iota_elim s Hs _ _ _ R) as (TG & _ & _).
  apply (TotF_elim s _ _ _ TG). rewrite ren_EqF.
  assert (H0 : prov2 (And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1) :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ)
                     (And (Dv s b1) (atv s (ren_tms G (wk (A s))) b1))) by (apply p_ax; left; reflexivity).
  apply (EqF_intro _ _ _ b1 b1); [exact (p_andE2 _ _ _ H0)|exact (p_andE2 _ _ _ H0)|exact (p_andE1 _ _ _ H0)].
Qed.

Lemma eq_subst_sem {Δ} (Ξ : list (form2 Δ)) (X : tms Sym2 Δ (gspec (Spec [ι s] P1))) Gt Gu :
  RelG (Spec [ι s] P1) Δ Ξ X X -> RelG (ι s) Δ Ξ Gt Gt -> RelG (ι s) Δ Ξ Gu Gu ->
  prov2 Ξ (EqF Gt Gu) -> prov2 Ξ (appX [gs] X (@acons _ Sym2 _ gs _ Gt anil)) ->
  prov2 Ξ (appX [gs] X (@acons _ Sym2 _ gs _ Gu anil)).
Proof.
  intros RX Rt Ru H1 H2. apply (EqF_elim _ _ _ _ H1).
  set (Ξ2 := EqB Gt Gu :: map (fun ψ => ren_tm ψ wk2) Ξ).
  assert (Hx : ext Ξ wk2 Ξ2) by apply ext_wk2.
  destruct (EqB_parts Ξ2 Gt Gu (or_introl eq_refl)) as (a0 & a1 & e).
  destruct (RelG_iota_elim s Hs _ _ _ (RelG_mono _ _ _ _ _ _ Rt Hx)) as (Tt & _ & Ft).
  destruct (RelG_iota_elim s Hs _ _ _ (RelG_mono _ _ _ _ _ _ Ru Hx)) as (Tu & _ & Fu).
  pose proof (p_ren _ _ _ _ H2 Hx) as H3. rewrite ren_appX in H3. rewrite ren_appX.
  assert (A1 : RelA [ι s] Ξ2 (@acons _ Sym2 _ gs _ (ren_tms Gt wk2) anil) (@acons _ Sym2 _ gs _ (sing s b2) anil))
    by (split; [exact (rel_sing Hper s Hs _ _ _ Tt Ft a0)|exact I]).
  assert (A2 : RelA [ι s] Ξ2 (@acons _ Sym2 _ gs _ (sing s b2) anil) (@acons _ Sym2 _ gs _ (sing s b1) anil))
    by (split; [exact (sing_sing Hper s Hs _ _ _ e)|exact I]).
  assert (A3 : RelA [ι s] Ξ2 (@acons _ Sym2 _ gs _ (sing s b1) anil) (@acons _ Sym2 _ gs _ (ren_tms Gu wk2) anil))
    by (split; [exact (sing_rel Hper s Hs _ _ _ Tu Fu a1)|exact I]).
  pose proof (rel_app [ι s] Ξ X X _ _ _ _ RX Hx A1) as I1.
  pose proof (rel_app [ι s] Ξ X X _ _ _ _ RX Hx A2) as I2.
  pose proof (rel_app [ι s] Ξ X X _ _ _ _ RX Hx A3) as I3.
  unfold vren in H3 |- *. cbn [vmap ahd atl] in H3 |- *.
  exact (p_iff1 _ _ _ I3 (p_iff1 _ _ _ I2 (p_iff1 _ _ _ I1 H3))).
Qed.

(** Le gabarit. *)
Definition egv {Γ} (X : var Γ gs) (x : ren (A s) Γ) : form2 Γ :=
  @tvar _ Sym2 Γ gs X (vcat (A s) (vals s x) anil).

Definition gab_eq : form2 (A P1 ++ map gspec [ι s; ι s]) :=
  Exs K (Exs K (And (And (egv (vr (A s) (vr (A s) (vr (A P1) (vz (Γ := [gs]))))) b2)
                         (egv (vr (A s) (vr (A s) (vr (A P1) (vs (vz (Γ := []) (σ := gs)))))) b1))
                    (Evv s b2 b1))).

Lemma vsubst_egv {Γ} (X : var Γ gs) (x : ren (A s) Γ) {Δ} (U : vec Sym2 Γ Δ) (x' : ren (A s) Δ) :
  (forall τ z, aget (x τ z) U = eta τ (x' τ z)) -> vsubst (egv X x) U = atv s (aget X U) x'.
Proof.
  intros H. unfold egv, atv. rewrite (vsubst_tvar (B := A s ++ []) (b := P2)). f_equal.
  rewrite vsubst_args_vcomp, vcomp_vcat. f_equal.
  apply args_ext; intros τ z. rewrite vsubst_args_vcomp, aget_vcomp. unfold vals. rewrite !aget_etas, vsubst_eta. apply H.
Qed.

Lemma gabP_eq {Δ} (a : args2 Δ (A P1)) (G0 G1 : tms Sym2 Δ gs) :
  vsubst gab_eq (vcat (A P1) a (@acons _ Sym2 _ gs _ G0 (@acons _ Sym2 _ gs _ G1 anil))) = EqF G0 G1.
Proof.
  unfold gab_eq, EqF, EqB. rewrite !vsubst_Exs. unfold And. rewrite !vsubst_Bin. f_equal. f_equal. f_equal; [f_equal|].
  - rewrite (vsubst_egv _ _ _ b2).
    + unfold vup. rewrite aget_vcat_r. unfold vren. rewrite aget_vmap, aget_vcat_r, aget_vmap, aget_vcat_r.
      cbn [aget ahd atl]. rewrite ren_tms_ren. reflexivity.
    + intros τ z. unfold vup, b2. rewrite aget_vcat_r. unfold vren. rewrite aget_vmap, aget_vcat_l, aget_etas, eta_ren.
      reflexivity.
  - rewrite (vsubst_egv _ _ _ b1).
    + unfold vup. rewrite aget_vcat_r. unfold vren. rewrite aget_vmap, aget_vcat_r, aget_vmap, aget_vcat_r.
      cbn [aget ahd atl]. rewrite ren_tms_ren. reflexivity.
    + intros τ z. unfold vup, b1. rewrite aget_vcat_l, aget_etas. reflexivity.
  - apply vsubst_Evv; intros τ z; unfold vup, b1, b2.
    + rewrite aget_vcat_r. unfold vren. rewrite aget_vmap, aget_vcat_l, aget_etas, eta_ren. reflexivity.
    + rewrite aget_vcat_l, aget_etas. reflexivity.
Qed.

Section Eq1.
Context {HQ1 : @HasEq Srt1 Sym1 P1 s}.
Hypothesis Geq : tl_gab T _ (@c_eq _ _ _ _ HQ1) = gab_eq.

Definition graph {Γ} (t : tm1 Γ s) {Δ} (g : args2 Δ (map gspec Γ)) : tms Sym2 Δ gs :=
  vsubst_tms (trtms (σ := ι s) t (map gspec Γ) (gid Γ)) g.

Lemma graph_var0 {Γ} (y : var Γ (ι s)) {Δ} (g : args2 Δ (map gspec Γ)) :
  graph (var0 (Sym := Sym1) y) g = aget (vmapg y) g.
Proof.
  unfold graph. change (var0 (Sym := Sym1) y) with (eta (Sym := Sym1) (ι s) y).
  rewrite trtms_eta, vsubst_eta. reflexivity.
Qed.

Lemma ltrv_eq {Γ} (t u : tm1 Γ s) {Δ} (g : args2 Δ (map gspec Γ)) :
  ltrv (Eq s t u) (gid Γ) g = EqF (graph t g) (graph u g).
Proof.
  unfold Eq. rewrite ltrv_tsym_P, Geq. unfold trvec. rewrite !tra_acons. cbn [vcomp vmap map ahd atl].
  apply gabP_eq.
Qed.

Lemma eq_gab_ok : gab_ok1 (@c_eq _ _ _ _ HQ1).
Proof.
  intros Δ Ξ g g' Hg. apply RelV_P. rewrite !gab_inst_P, Geq.
  rewrite (args_eta (σ := gs) (Θ := [gs]) g), (args_eta (σ := gs) (Θ := [gs]) g'),
    (args_eta (σ := gs) (Θ := []) (atl g)), (args_eta (σ := gs) (Θ := []) (atl g')),
    (args_nil (atl (atl g))), (args_nil (atl (atl g'))), !gabP_eq.
  destruct Hg as (H0 & H1 & _).
  assert (Hi : forall φ, incl Ξ (φ :: Ξ)) by (intros φ χ Hχ; right; exact Hχ).
  apply Iff_of; apply p_impI; (eapply eq_transfer; [| |apply p_ax; left; reflexivity]);
    apply RelG_incl with (Ξ := Ξ); auto using RelG_iota_sym.
Qed.

Lemma eq_rules_ok : forall i, rule_ok (@eq_rules _ Sym1 P1 s HQ1 i).
Proof.
  intros [] Δ Ξ w Hw Hp; cbn [eq_rules mkr d_concl d_prems d_ctx] in *;
    unfold good in Hw; cbn [RelA map] in Hw.
  - rewrite ltrv_eq, !graph_var0. apply eq_refl_sem, Hw.
  - destruct Hw as (HX & Ht & Hu & _).
    pose proof (use_prem0 _ Ξ w (Hp _ in1)) as H1. rewrite ltrv_eq, !graph_var0 in H1.
    pose proof (use_prem0 _ Ξ w (Hp _ in2)) as H2. rewrite ltrv_app1 in H2.
    rewrite ltrv_app1. exact (eq_subst_sem _ _ _ _ HX Ht Hu H1 H2).
Qed.
End Eq1.

End Equality.


(** * La préservation des conversions, réduite aux règles génératrices *)

Section PER.

Context (Hper : per_ok).

(** ** Un graphe de valeurs vu comme un graphe d'argument *)

Section Values.
Context (s : Srt1) (Hs : s <> P1).
Local Notation K := (vblk s).

Definition gr {Δ} : ren (A s ++ Δ) ((A s ++ []) ++ Δ) :=
  fun σ v => match vsplit (A s) v with inl z => vl Δ (vl [] z) | inr y => vr (A s ++ []) y end.

Definition graphOf {Δ} (B : form2 (A s ++ Δ)) : tms Sym2 Δ (gspec (ι s)) := ren_tm B gr.

Ltac rsimp := unfold gr, b1, b2, rcomp, wk; change (A s) with (blk K) in *;
  repeat rewrite ?upr_vl, ?upr_vr, ?vsplit_vl, ?vsplit_vr, ?catr_vl, ?catr_vr; reflexivity.

Lemma ren_graphOf {Δ} (B : form2 (A s ++ Δ)) {Δ'} (ρ : ren Δ Δ') :
  ren_tms (graphOf B) ρ = graphOf (ren_tm B (upr (A s) ρ)).
Proof.
  unfold graphOf, ren_tms. cbn [dom gspec map]. rewrite !ren_ren. apply ren_ext; intros σ v.
  vcase v; rsimp.
Qed.

Lemma atv_graphOf {Δ} (B : form2 (A s ++ Δ)) (x : ren (A s) Δ) :
  atv s (graphOf B) x = ren_tm B (catr (K := K) x).
Proof.
  unfold atv, graphOf. rewrite happ_vsubst, vsubst_ren, ren_as_vsubst. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite !aget_vpre. vcase v; unfold gr.
  - rewrite vsplit_vl, !aget_vcat_l. unfold vals. rewrite aget_etas, aget_vid.
    change (A s) with (blk K) in *. rewrite catr_vl. reflexivity.
  - rewrite vsplit_vr, aget_vcat_r. change (A s) with (blk K) in *. rewrite catr_vr. reflexivity.
Qed.

Lemma gapp_graphOf {Δ} (B : form2 (A s ++ Δ)) (h : args2 Δ (map gspec [])) :
  gapp (D:=[]) (s:=s) (graphOf B) rid h = B.
Proof.
  unfold gapp, graphOf. cbn [map]. rewrite ren_ren, vsubst_ren. rewrite <- (vsubst_vid B) at 2. f_equal.
  apply vec_ext; intros σ v; unfold vget. rewrite aget_vpre, aget_vid. unfold rcomp.
  vcase v; unfold gr; [rewrite vsplit_vl|rewrite vsplit_vr]; rewrite ?upr_vl, ?upr_vr.
  - rewrite !aget_vcat_l. unfold vals. rewrite aget_etas. reflexivity.
  - rewrite aget_vcat_r, aget_etas. reflexivity.
Qed.

Definition FunF {Δ} (B B' : form2 (A s ++ Δ)) : form2 Δ :=
  Alls K (Alls K
    (Imp (ren_tm B (upr (A s) (wk (A s))))
         (Imp (ren_tm B' (fun τ v => match vsplit (A s) v with
                                     | inl z => vr (A s) (vl Δ z)
                                     | inr y => vr (A s) (vr (A s) y)
                                     end))
              (Evv s b1 b2)))).

Lemma ren_FunF {Δ} (B B' : form2 (A s ++ Δ)) {Δ'} (ρ : ren Δ Δ') :
  ren_tm (FunF B B') ρ = FunF (ren_tm B (upr (A s) ρ)) (ren_tm B' (upr (A s) ρ)).
Proof.
  unfold FunF. rewrite !ren_Alls, !ren_Imp, ren_Evv, !ren_ren. f_equal. f_equal. f_equal; [|f_equal].
  - apply ren_ext; intros σ v. unfold rcomp. vcase v; [rsimp|]. rsimp.
  - apply ren_ext; intros σ v. unfold rcomp. vcase v; rsimp.
  - apply Evv_ext; intros τ z; rsimp.
Qed.

Lemma RelV_graph_intro {Δ} (Ξ : list (form2 Δ)) B B' :
  RelV s Ξ B B' -> RelG (ι s) Δ Ξ (graphOf B) (graphOf B').
Proof.
  unfold RelV. destruct (eqs1 s P1) as [e|_]; [exfalso; exact (Hs e)|]. intros (T1 & T2 & F).
  assert (ET : forall B0 : form2 (A s ++ Δ), TotF s (graphOf B0) = Exs K (And (Dv s b1) B0)).
  { intros B0. rewrite <- (ren_id (TotF s (graphOf B0))), (TotF_gapp s _ rid anil), gapp_graphOf.
    reflexivity. }
  apply RelG_iota_intro; [exact Hs|rewrite ET; exact T1|rewrite ET; exact T2|].
  intros Δ' ρ Ξ' x y Hx H1 H2. pose proof (p_ren _ _ _ _ F Hx) as F'. change (prov2 Ξ' (ren_tm (FunF B B') ρ)) in F'.
  rewrite (ren_FunF B B' ρ) in F'. apply (fun_inst s _ _ _ x y) in F'.
  rewrite ren_graphOf, atv_graphOf in H1, H2.
  exact (p_impE _ _ _ (p_impE _ _ _ F' H1) H2).
Qed.

Lemma RelV_graph_elim {Δ} (Ξ : list (form2 Δ)) B B' :
  RelG (ι s) Δ Ξ (graphOf B) (graphOf B') -> RelV s Ξ B B'.
Proof.
  intros H. cbn [RelG] in H. pose proof (H Δ rid Ξ (ext_refl Ξ) anil anil I) as H'.
  rewrite !gapp_graphOf in H'. exact H'.
Qed.

Lemma RelG_iota_trans {Δ} (Ξ : list (form2 Δ)) G G' G'' :
  RelG (ι s) Δ Ξ G G' -> RelG (ι s) Δ Ξ G' G'' -> RelG (ι s) Δ Ξ G G''.
Proof.
  intros H1 H2. destruct (RelG_iota_elim s Hs _ _ _ H1) as (T1 & T2 & F1).
  destruct (RelG_iota_elim s Hs _ _ _ H2) as (_ & T3 & F2).
  apply RelG_iota_intro; [exact Hs|exact T1|exact T3|].
  intros Δ' ρ Ξ' x z Hx A1 A2. pose proof (TotF_ren s _ _ _ _ T2 Hx) as T2'.
  apply (TotF_elim s _ _ _ T2'). rewrite ren_Evv.
  set (Ξ1 := And (Dv s b1) (atv s (ren_tms (ren_tms G' ρ) (wk (A s))) b1)
             :: map (fun ψ => ren_tm ψ (wk (A s))) Ξ').
  assert (Hx1 : ext Ξ' (wk (A s)) Ξ1) by apply ext_wk_cons.
  assert (c : prov2 Ξ1 (atv s (ren_tms (ren_tms G' ρ) (wk (A s))) b1))
    by (apply p_andE2 with (Dv s b1); apply p_ax; left; reflexivity).
  rewrite ren_tms_ren in c.
  apply (p_trans Hper s Hs _ _ b1).
  - apply (F1 _ _ Ξ1 _ b1 (ext_trans _ _ _ _ _ Hx Hx1)); [|exact c].
    eapply p_eq; [|exact (p_ren _ _ _ _ A1 Hx1)]. rewrite ren_atv, ren_tms_ren. reflexivity.
  - apply (F2 _ _ Ξ1 b1 _ (ext_trans _ _ _ _ _ Hx Hx1)); [exact c|].
    eapply p_eq; [|exact (p_ren _ _ _ _ A2 Hx1)]. rewrite ren_atv, ren_tms_ren. reflexivity.
Qed.

End Values.

Lemma RelV_sym s {Δ} (Ξ : list (form2 Δ)) B B' : RelV s Ξ B B' -> RelV s Ξ B' B.
Proof.
  destruct (eqs1 s P1) as [->|Hs].
  - rewrite !RelV_P. apply p_iff_sym.
  - intros H. apply (RelV_graph_elim s), (RelG_iota_sym Hper s Hs), (RelV_graph_intro s Hs), H.
Qed.

Lemma RelV_trans s {Δ} (Ξ : list (form2 Δ)) B B' B'' :
  RelV s Ξ B B' -> RelV s Ξ B' B'' -> RelV s Ξ B B''.
Proof.
  destruct (eqs1 s P1) as [->|Hs].
  - rewrite !RelV_P. apply p_iff_trans.
  - intros H1 H2. apply (RelV_graph_elim s), (RelG_iota_trans s Hs _ _ (graphOf s B'));
      apply (RelV_graph_intro s Hs); assumption.
Qed.

(** ** La relation logique est une équivalence partielle *)

Definition RelG_PER (σ : spec Srt1) : Prop :=
  (forall Δ (Ξ : list (form2 Δ)) R R', RelG σ Δ Ξ R R' -> RelG σ Δ Ξ R' R) /\
  (forall Δ (Ξ : list (form2 Δ)) R R' R'', RelG σ Δ Ξ R R' -> RelG σ Δ Ξ R' R'' -> RelG σ Δ Ξ R R'').

Lemma RelA_PER D : (forall σ, var D σ -> RelG_PER σ) ->
  (forall Δ (Ξ : list (form2 Δ)) a a', RelA D Ξ a a' -> RelA D Ξ a' a) /\
  (forall Δ (Ξ : list (form2 Δ)) a a' a'', RelA D Ξ a a' -> RelA D Ξ a' a'' -> RelA D Ξ a a'').
Proof.
  induction D as [|δ D IH]; intros HP; [split; intros; exact I|].
  destruct (IH (fun σ x => HP σ (vs x))) as [S Tr]. destruct (HP δ vz) as [Sδ Tδ].
  split.
  - intros Δ Ξ a a' [H1 H2]. split; [apply Sδ, H1|apply S, H2].
  - intros Δ Ξ a a' a'' [H1 H2] [H3 H4]. split; [exact (Tδ _ _ _ _ _ H1 H3)|exact (Tr _ _ _ _ _ H2 H4)].
Qed.

Theorem RelG_per σ : RelG_PER σ.
Proof.
  induction σ as [D c IH] using spec_rect'.
  destruct (RelA_PER D IH) as [SA TA]. split.
  - intros Δ Ξ R R' H. cbn [RelG] in H |- *. intros Δ' ρ Ξ' Hx h h' Hh.
    apply RelA_fix in Hh. apply RelV_sym, H; [exact Hx|]. apply RelA_fix, SA, Hh.
  - intros Δ Ξ R R' R'' H1 H2. cbn [RelG] in H1, H2 |- *. intros Δ' ρ Ξ' Hx h h'' Hh.
    apply RelA_fix in Hh. assert (Hh2 : RelA D Ξ' h'' h'') by exact (TA _ _ _ _ _ (SA _ _ _ _ Hh) Hh).
    apply (RelV_trans _ _ _ (gapp R' ρ h'')).
    + apply H1; [exact Hx|apply RelA_fix, Hh].
    + apply H2; [exact Hx|apply RelA_fix, Hh2].
Qed.

Lemma RelA_sym D {Δ} (Ξ : list (form2 Δ)) a a' : RelA D Ξ a a' -> RelA D Ξ a' a.
Proof. apply (proj1 (RelA_PER D (fun σ _ => RelG_per σ))). Qed.

Lemma RelA_trans D {Δ} (Ξ : list (form2 Δ)) a a' a'' : RelA D Ξ a a' -> RelA D Ξ a' a'' -> RelA D Ξ a a''.
Proof. apply (proj2 (RelA_PER D (fun σ _ => RelG_per σ))). Qed.

(** ** Le système de calcul des termes à traductions reliées *)

Definition relconv : trel Sym1 :=
  fun Γ s t u => forall Δ (Ξ : list (form2 Δ)) (g g' : args2 Δ (map gspec Γ)),
    RelA Γ Ξ g g' -> RelV s Ξ (trv t (gid Γ) g) (trv u (gid Γ) g').

Context (Hgab : gab_ok).

Lemma relconv_refl Γ s (t : tm1 Γ s) : relconv Γ s t t.
Proof. intros Δ Ξ g g' Hg. exact (proj1 (fundamental Hgab) _ _ t _ _ _ _ Hg). Qed.

Lemma relconv_sym Γ s (t u : tm1 Γ s) : relconv Γ s t u -> relconv Γ s u t.
Proof. intros H Δ Ξ g g' Hg. apply RelV_sym, H, RelA_sym, Hg. Qed.

Lemma relconv_trans Γ s (t u w : tm1 Γ s) : relconv Γ s t u -> relconv Γ s u w -> relconv Γ s t w.
Proof.
  intros H1 H2 Δ Ξ g g' Hg. apply (RelV_trans _ _ _ (trv u (gid Γ) g')); [apply H1, Hg|].
  apply H2. exact (RelA_trans _ _ _ _ _ (RelA_sym _ _ _ _ Hg) Hg).
Qed.

Lemma trv_vsubst {Γ Θ s} (t : tm1 Γ s) (v : vec Sym1 Γ Θ) {Δ} (g : args2 Δ (map gspec Θ)) :
  trv (vsubst t v) (gid Θ) g = trv t (gid Γ) (trvec v g).
Proof.
  unfold trv.
  rewrite (tr_vsubst t v (A s ++ map gspec Θ) (fun σ x => vr (A s) (gid Θ σ x)) (fun τ z => vl _ z)
             (A s ++ map gspec Γ) (fun σ x => vr (A s) (gid Γ σ x)) (fun τ z => vl _ z)
             (vcat (A s) (vals s (fun τ z => vl _ z)) (tra v (A s ++ map gspec Θ) (fun σ x => vr (A s) (gid Θ σ x))))).
  - rewrite vsubst_vsubst. f_equal. apply vals_tra_vsubst.
  - intros σ x. rewrite aget_vcat_r. apply aget_tra.
  - intros τ z. rewrite aget_vcat_l. unfold vals. rewrite aget_etas. reflexivity.
Qed.

Lemma RelA_of_aget D {Δ} (Ξ : list (form2 Δ)) (a a' : args2 Δ (map gspec D)) :
  (forall σ (x : var D σ), RelG σ Δ Ξ (aget (vmapg x) a) (aget (vmapg x) a')) -> RelA D Ξ a a'.
Proof.
  intros H. rewrite (vmapg_ext a (gvec D (fun σ x => aget (vmapg x) a))), (vmapg_ext a' (gvec D (fun σ x => aget (vmapg x) a'))).
  - apply RelA_gvec, H.
  - intros σ x. rewrite aget_gvec. reflexivity.
  - intros σ x. rewrite aget_gvec. reflexivity.
Qed.

Lemma relconv_subst Γ Δ s (t t' : tm1 Γ s) (v v' : vec Sym1 Γ Δ) :
  relconv Γ s t t' -> arel relconv v v' -> relconv Δ s (vsubst t v) (vsubst t' v').
Proof.
  intros Ht Hv Δ' Ξ g g' Hg. rewrite !trv_vsubst. apply Ht.
  apply RelA_of_aget. intros σ x. rewrite !aget_trvec. destruct σ as [D c].
  apply (proj1 (arel_aget _ _ _ _ _)) with (z := x) in Hv.
  cbn [RelG]. intros Δ'' ρ Ξ' Hx h h' Hh. apply RelA_fix in Hh.
  rewrite (gapp_trtms (aget x v) g ρ h (gcat h (vren g ρ))), (gapp_trtms (aget x v') g' ρ h' (gcat h' (vren g' ρ))).
  - apply Hv. apply RelA_gcat; [exact Hh|]. rewrite <- !ren_args_vren. exact (RelA_mono _ _ _ _ _ _ Hg Hx).
  - intros; apply gcat_vl.
  - intros; rewrite gcat_vr, aget_vren; reflexivity.
  - intros; apply gcat_vl.
  - intros; rewrite gcat_vr, aget_vren; reflexivity.
Qed.

Definition relsys : system Sym1 := {|
  conv := relconv;
  conv_refl := relconv_refl;
  conv_sym := relconv_sym;
  conv_trans := relconv_trans;
  conv_subst := relconv_subst
|}.

(** Si le calcul de L1 est engendré par des règles, il suffit de vérifier
    que chaque règle relie les traductions de ses deux membres. *)
Theorem conv_ok_generated {I} (CR : I -> rule Sym1) :
  (forall Γ s (t u : tm1 Γ s), conv (l_calc Sym1 L1) t u -> conv (generated CR) t u) ->
  (forall i, relconv _ _ (r_lhs (CR i)) (r_rhs (CR i))) ->
  conv_ok.
Proof.
  intros Hc Hr Γ s t u H Δ Ξ g g' Hg.
  exact (generated_least CR relsys Hr _ _ _ _ (Hc _ _ _ _ H) _ _ _ _ Hg).
Qed.

End PER.


(** ** Assemblage *)

Lemma rule_ok_rsum {I J} (R1 : I -> drule Sym1 P1) (R2 : J -> drule Sym1 P1) :
  (forall i, rule_ok (R1 i)) -> (forall j, rule_ok (R2 j)) -> forall k, rule_ok (rsum R1 R2 k).
Proof. intros H1 H2 [i|j]; [apply H1|apply H2]. Qed.

(** Les deux énoncés à prouver. *)
Definition translation_theorem : Prop := obligations -> translation_sound.
Definition translation_fo_theorem : Prop := obligations -> translation_fo.

(** Le théorème de traduction. *)
Theorem translation : translation_theorem.
Proof. exact translation_sound_proof. Qed.

(** Le cas du premier ordre. *)
Theorem translation_first_order : translation_fo_theorem.
Proof. exact translation_fo_proof. Qed.

End TrGraph.

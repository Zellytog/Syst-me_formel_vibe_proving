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
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment Propositional.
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

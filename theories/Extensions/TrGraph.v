(** * Traductions par graphes : définitions et énoncé du théorème

    Le théorème de traduction général du § 14 du document récapitulatif.
    Ce fichier ne contient que les **définitions** et les **énoncés**
    (sous forme de [Definition … : Prop]) : les preuves viendront ensuite.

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
From SF.Syntax Require Import Spec Terms Vectors.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment Propositional.
From SF.Quantifiers Require Import Quant.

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

(** Les deux énoncés à prouver. *)
Definition translation_theorem : Prop := obligations -> translation_sound.
Definition translation_fo_theorem : Prop := obligations -> translation_fo.

End TrGraph.

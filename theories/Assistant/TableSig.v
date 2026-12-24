(** * Signatures et théories décrites par des tables

    Noyau de l'assistant de preuve. Un fichier source est compilé en
    **données** : une table de symboles et une table de gabarits de règles.
    Tout le reste est défini et prouvé ici, une fois pour toutes.

    - Les sortes sont celles du système libre ([Free.v]) sur des sortes de
      base nommées par des chaînes, à un ordre (n,p) donné.
    - Les constantes du système libre sont données par une **table** : un
      nom, un nombre de paramètres de sorte, des gardes, et une
      spécification écrite comme un **gabarit** où les paramètres
      apparaissent ([sexp], [sspec]). Une constante est un nom appliqué à
      des sortes, pour lequel le gabarit s'instancie en une spécification
      bien formée à l'ordre (n,p) ([kspec]) : la troncature est automatique.
    - Les symboles bruts du vérificateur sont les symboles intrinsèques
      eux-mêmes ([RSym := {σ & fsym σ}]) ; leur égalité décidable passe par
      une **clé** concrète ([key_of], injective).
    - Les règles sont des **gabarits** paramétrés par des sortes, nommés ;
      une règle brute est un nom appliqué à des sortes ([rule_of]), ce qui
      est la forme attendue par [Check.v].
    - Le prélude logique (déduction naturelle intuitionniste d'ordre (n,p),
      tiers exclu en option) est écrit lui aussi comme une table de
      gabarits.

    La normalisation forte et la confluence de β valent pour tous ces
    systèmes ([FreeSN.v], avec [string_dec]). *)

From Stdlib Require Import List String Bool Arith Eqdep_dec.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Normalization Require Import Reduction FreeSN Confluence.
From SF.Checker Require Import Raw Check Conv.

Local Open Scope string_scope.

(** ** Sortes nommées *)

Definition bty : Type := fty string.

Definition bty_dec : forall a b : bty, {a = b} + {a <> b} := fty_dec string string_dec.

(** Gabarits de sortes : des variables (paramètres de sorte), des sortes de
    base, O et les flèches. *)
Inductive sexp : Type :=
| sV (i : nat)
| sB (b : string)
| sOO
| sArr (a b : sexp).

Fixpoint sinst (ps : list bty) (e : sexp) : option bty :=
  match e with
  | sV i => nth_error ps i
  | sB b => Some (tbase b)
  | sOO => Some tO
  | sArr a b =>
      match sinst ps a, sinst ps b with
      | Some a', Some b' => Some (tarr a' b')
      | _, _ => None
      end
  end.

(** Gabarits de spécifications. *)
Inductive sspec : Type := SSpec (dom : list sspec) (cod : sexp).

Definition sι (e : sexp) : sspec := SSpec [] e.

(** Gardes sur les paramètres. *)
Inductive guard : Type :=
| gQuant (e : sexp)          (* sorte quantifiable *)
| gData (e : sexp).          (* hauteur propositionnelle nulle *)

Section Order.

Context (n p : bound).

Local Notation srt := (srt string n p).

(** Une sorte nommée est-elle une sorte à l'ordre (n,p) ? *)
Definition to_srt (t : bty) : option srt :=
  (if inb string n p t as b return inb string n p t = b -> option srt
   then fun h => Some (exist _ t h) else fun _ => None) eq_refl.

Fixpoint inst_spec (ps : list bty) (σ : sspec) : option (spec srt) :=
  match σ with
  | SSpec D c =>
      match (fix go (L : list sspec) : option (list (spec srt)) :=
               match L with
               | [] => Some []
               | τ :: L' =>
                   match inst_spec ps τ, go L' with
                   | Some τ', Some L'' => Some (τ' :: L'')
                   | _, _ => None
                   end
               end) D,
            option_map (fun x => x) (match sinst ps c with Some c' => to_srt c' | None => None end) with
      | Some D', Some c' => Some (Spec D' c')
      | _, _ => None
      end
  end.

Fixpoint inst_specs (ps : list bty) (L : list sspec) : option (list (spec srt)) :=
  match L with
  | [] => Some []
  | τ :: L' =>
      match inst_spec ps τ, inst_specs ps L' with
      | Some τ', Some L'' => Some (τ' :: L'')
      | _, _ => None
      end
  end.

Definition guard_ok (ps : list bty) (g : guard) : bool :=
  match g with
  | gQuant e => match sinst ps e with Some t => qb string n p t && inb string n p t | None => false end
  | gData e => match sinst ps e with Some t => Nat.eqb (snd (tgr t)) 0 | None => false end
  end.

(** ** La table des constantes *)

Record sdecl : Type := {
  sd_name : string;
  sd_arity : nat;              (* nombre de paramètres de sorte *)
  sd_guards : list guard;
  sd_spec : sspec
}.

Definition table : Type := list sdecl.

Definition find_decl (tbl : table) (nm : string) : option sdecl :=
  find (fun d => String.eqb (sd_name d) nm) tbl.

(** Une constante brute : un nom et des sortes pour ses paramètres. *)
Definition cname : Type := (string * list bty)%type.

Definition cname_dec : forall a b : cname, {a = b} + {a <> b}.
Proof. decide equality; [apply list_eq_dec, bty_dec|apply string_dec]. Defined.

Definition kspec (tbl : table) (r : cname) : option (spec srt) :=
  match find_decl tbl (fst r) with
  | Some d =>
      if Nat.eqb (List.length (snd r)) (sd_arity d) && forallb (guard_ok (snd r)) (sd_guards d)
      then inst_spec (snd r) (sd_spec d)
      else None
  | None => None
  end.

(** ** Égalité décidable des sortes, transparente

    Le vérificateur transporte des termes le long d'égalités de sortes
    ([eq_rect] dans l'élaboration). Pour que [vm_compute] les réduise, la
    preuve d'égalité doit se réduire à [eq_refl] sur des sortes closes :
    on n'utilise pas [UIP_dec] (opaque), mais une unicité des preuves de
    [b = true] écrite à la main. *)

Definition true_canon (h : true = true) : h = eq_refl :=
  match h as h0 in _ = b0
        return (match b0 return true = b0 -> Prop with
                | true => fun h1 => h1 = eq_refl
                | false => fun _ => True
                end) h0
  with eq_refl => eq_refl end.

Definition uip_true (b : bool) : forall h h' : b = true, h = h' :=
  match b as b0 return forall h h' : b0 = true, h = h' with
  | true => fun h h' => eq_trans (true_canon h) (eq_sym (true_canon h'))
  | false => fun h => match h in _ = b0 return (match b0 with true => forall h', h = h' | false => True end) with eq_refl => I end
  end.

Definition sdec (a b : srt) : {a = b} + {a <> b}.
Proof.
  refine (match a, b with exist _ x hx, exist _ y hy => _ end).
  refine (match bty_dec x y with left e => left _ | right ne => right _ end).
  - refine (match e in _ = y0 return forall hy0 : inb string n p y0 = true, exist _ x hx = exist _ y0 hy0 with
            | eq_refl => fun hy0 => f_equal (exist _ x) (uip_true _ hx hy0) end hy).
  - intros E. apply ne. exact (f_equal (@proj1_sig _ _) E).
Defined.

Definition spdec := spec_dec sdec.

Section Table.

Context (hO : inb string n p tO = true) (tbl : table).

(** Les constantes de la signature : les noms pour lesquels le gabarit
    s'instancie. *)
Definition K (σ : spec srt) : Type := { r : cname | kspec tbl r = Some σ }.

Definition Sym : spec srt -> Type := fsym hO K.

(** ** Symboles bruts : les symboles intrinsèques, avec une clé concrète *)

Definition RSym : Type := { σ : spec srt & Sym σ }.

Inductive key : Type :=
| kLam (a b : bty) | kApp (a b : bty)
| kImp | kAnd | kOr | kTop | kBot
| kAll (s : bty) | kEx (s : bty) | kEq (s : bty)
| kConst (r : cname).

Definition key_dec : forall a b : key, {a = b} + {a <> b}.
Proof. decide equality; first [apply bty_dec|apply cname_dec]. Defined.

Definition key_of (x : RSym) : key :=
  match projT2 x with
  | f_lam _ _ _ _ _ a b _ _ => kLam (proj1_sig a) (proj1_sig b)
  | f_app _ _ _ _ _ a b _ _ => kApp (proj1_sig a) (proj1_sig b)
  | f_imp _ _ _ _ _ => kImp
  | f_and _ _ _ _ _ => kAnd
  | f_or _ _ _ _ _ => kOr
  | f_top _ _ _ _ _ => kTop
  | f_bot _ _ _ _ _ => kBot
  | f_all _ _ _ _ _ s _ => kAll (proj1_sig s)
  | f_ex _ _ _ _ _ s _ => kEx (proj1_sig s)
  | f_eq _ _ _ _ _ s _ => kEq (proj1_sig s)
  | f_const _ _ _ _ _ _ k => kConst (proj1_sig k)
  end.

Lemma srt_proj (a b : srt) : proj1_sig a = proj1_sig b -> a = b.
Proof.
  destruct a as [a ha], b as [b hb]; cbn; intros ->. f_equal. apply UIP_dec, bool_dec.
Qed.

Lemma farr_canon (a b c : srt) (w : farr string n p a b c) :
  { h : inb string n p (tarr (proj1_sig a) (proj1_sig b)) = true &
    existT (fun c => farr string n p a b c) c w = existT _ (exist _ _ h) (farr_i string n p a b h) }.
Proof. destruct w as [a b h]. exists h. reflexivity. Defined.

Lemma farr_unique (a b c : srt) (w w' : farr string n p a b c) : w = w'.
Proof.
  destruct (farr_canon a b c w) as [h E], (farr_canon a b c w') as [h' E'].
  assert (h = h') as <- by apply UIP_dec, bool_dec.
  rewrite <- E' in E. apply (inj_pair2_eq_dec _ sdec) in E. exact E.
Qed.



Lemma opt_spec_dec : forall a b : option (spec srt), {a = b} + {a <> b}.
Proof. decide equality. apply spdec. Defined.

Lemma key_inj (x y : RSym) : key_of x = key_of y -> x = y.
Proof.
  destruct x as [σ c], y as [σ' c'].
  destruct c as [a b c0 w|a b c0 w| | | | | |s q|s q|s q|σ k];
  destruct c' as [a' b' c0' w'|a' b' c0' w'| | | | | |s' q'|s' q'|s' q'|σ'' k'];
  unfold key_of; cbn; intros E; try discriminate E; try reflexivity.
  - injection E as Ea Eb. apply srt_proj in Ea, Eb. subst a' b'.
    destruct w as [a b h], w' as [a' b' h'].
    assert (h = h') as <- by apply UIP_dec, bool_dec. reflexivity.
  - injection E as Ea Eb. apply srt_proj in Ea, Eb. subst a' b'.
    destruct w as [a b h], w' as [a' b' h'].
    assert (h = h') as <- by apply UIP_dec, bool_dec. reflexivity.
  - injection E as Es. apply srt_proj in Es. subst s'.
    assert (q = q') as <- by apply UIP_dec, bool_dec. reflexivity.
  - injection E as Es. apply srt_proj in Es. subst s'.
    assert (q = q') as <- by apply UIP_dec, bool_dec. reflexivity.
  - injection E as Es. apply srt_proj in Es. subst s'.
    assert (q = q') as <- by apply UIP_dec, bool_dec. reflexivity.
  - injection E as Er. destruct k as [r e], k' as [r' e']. cbn in Er. subst r'.
    assert (σ = σ'') as <- by (rewrite e in e'; injection e' as e'; exact e').
    assert (e = e') as <- by apply UIP_dec, opt_spec_dec. reflexivity.
Qed.

Definition rsym_eq_dec (x y : RSym) : {x = y} + {x <> y} :=
  match key_dec (key_of x) (key_of y) with
  | left e => left (key_inj x y e)
  | right ne => right (fun e => ne (f_equal key_of e))
  end.

Definition rspec : RSym -> spec srt := @projT1 _ _.
Definition rsym_of (r : RSym) : Sym (rspec r) := projT2 r.
Definition renc (σ : spec srt) (c : Sym σ) : RSym := existT _ σ c.

Lemma renc_spec σ (c : Sym σ) : rspec (renc σ c) = σ.
Proof. reflexivity. Defined.

Lemma renc_sym σ (c : Sym σ) : eq_rect _ Sym (rsym_of (renc σ c)) _ (renc_spec σ c) = c.
Proof. reflexivity. Qed.

Lemma renc_rsym r : renc _ (rsym_of r) = r.
Proof. destruct r; reflexivity. Qed.

(** ** Gabarits de symboles et de termes *)

Inductive tsym : Type :=
| tLam (a b : sexp) | tApp (a b : sexp)
| tImp | tAnd | tOr | tTop | tBot
| tAll (s : sexp) | tEx (s : sexp) | tEq (s : sexp)
| tConst (nm : string) (ps : list sexp).

Fixpoint sinsts (ps : list bty) (l : list sexp) : option (list bty) :=
  match l with
  | [] => Some []
  | e :: l' =>
      match sinst ps e, sinsts ps l' with
      | Some t, Some L => Some (t :: L)
      | _, _ => None
      end
  end.

Definition to_qsrt (t : bty) : option { s : srt & qb string n p (proj1_sig s) = true } :=
  match to_srt t with
  | Some s =>
      (if qb string n p (proj1_sig s) as b return qb string n p (proj1_sig s) = b -> _
       then fun q => Some (existT _ s q) else fun _ => None) eq_refl
  | None => None
  end.

Definition mk_lam (a b : srt) : option RSym :=
  (if inb string n p (tarr (proj1_sig a) (proj1_sig b)) as bb
      return inb string n p (tarr (proj1_sig a) (proj1_sig b)) = bb -> option RSym
   then fun h => Some (existT _ _ (@f_lam string n p hO K a b _ (farr_i string n p a b h)))
   else fun _ => None) eq_refl.

Definition mk_app (a b : srt) : option RSym :=
  (if inb string n p (tarr (proj1_sig a) (proj1_sig b)) as bb
      return inb string n p (tarr (proj1_sig a) (proj1_sig b)) = bb -> option RSym
   then fun h => Some (existT _ _ (@f_app string n p hO K a b _ (farr_i string n p a b h)))
   else fun _ => None) eq_refl.

Definition mk_const (r : cname) : option RSym :=
  (match kspec tbl r as o return kspec tbl r = o -> option RSym with
   | Some σ => fun e => Some (existT _ σ (@f_const string n p hO K σ (exist _ r e)))
   | None => fun _ => None
   end) eq_refl.

(** Instanciation d'un gabarit de symbole par des sortes. *)
Definition inst_tsym (ps : list bty) (c : tsym) : option RSym :=
  match c with
  | tLam a b =>
      match sinst ps a, sinst ps b with
      | Some a', Some b' =>
          match to_srt a', to_srt b' with
          | Some sa, Some sb => mk_lam sa sb
          | _, _ => None
          end
      | _, _ => None
      end
  | tApp a b =>
      match sinst ps a, sinst ps b with
      | Some a', Some b' =>
          match to_srt a', to_srt b' with
          | Some sa, Some sb => mk_app sa sb
          | _, _ => None
          end
      | _, _ => None
      end
  | tImp => Some (existT _ _ (@f_imp string n p hO K))
  | tAnd => Some (existT _ _ (@f_and string n p hO K))
  | tOr => Some (existT _ _ (@f_or string n p hO K))
  | tTop => Some (existT _ _ (@f_top string n p hO K))
  | tBot => Some (existT _ _ (@f_bot string n p hO K))
  | tAll e =>
      match sinst ps e with
      | Some t => match to_qsrt t with
                  | Some (existT _ s q) => Some (existT _ _ (@f_all string n p hO K s q))
                  | None => None end
      | None => None
      end
  | tEx e =>
      match sinst ps e with
      | Some t => match to_qsrt t with
                  | Some (existT _ s q) => Some (existT _ _ (@f_ex string n p hO K s q))
                  | None => None end
      | None => None
      end
  | tEq e =>
      match sinst ps e with
      | Some t => match to_qsrt t with
                  | Some (existT _ s q) => Some (existT _ _ (@f_eq string n p hO K s q))
                  | None => None end
      | None => None
      end
  | tConst nm l =>
      match sinsts ps l with
      | Some ts => mk_const (nm, ts)
      | None => None
      end
  end.

(** Instanciation d'un terme gabarit. *)
Fixpoint inst_rtm (ps : list bty) (t : rtm tsym) : option (rtm RSym) :=
  match t with
  | rvar i a => option_map (rvar i) (inst_rargs ps a)
  | rsym c a =>
      match inst_tsym ps c, inst_rargs ps a with
      | Some c', Some a' => Some (rsym c' a')
      | _, _ => None
      end
  end
with inst_rargs (ps : list bty) (a : rargs tsym) : option (rargs RSym) :=
  match a with
  | rnil => Some rnil
  | rcons t a' =>
      match inst_rtm ps t, inst_rargs ps a' with
      | Some t', Some a'' => Some (rcons t' a'')
      | _, _ => None
      end
  end.

Fixpoint inst_rtms (ps : list bty) (l : list (rtm tsym)) : option (list (rtm RSym)) :=
  match l with
  | [] => Some []
  | t :: l' =>
      match inst_rtm ps t, inst_rtms ps l' with
      | Some t', Some L => Some (t' :: L)
      | _, _ => None
      end
  end.

(** ** Gabarits de règles *)

Record tpremise : Type := {
  tp_ext : list sspec;
  tp_hyps : list (rtm tsym);
  tp_goal : rtm tsym
}.

Record rtemplate : Type := {
  rt_name : string;
  rt_arity : nat;
  rt_guards : list guard;
  rt_ctx : list sspec;
  rt_prems : list tpremise;
  rt_concl : rtm tsym
}.

Definition inst_prem (ps : list bty) (q : tpremise) : option (rpremise srt RSym) :=
  match inst_specs ps (tp_ext q), inst_rtms ps (tp_hyps q), inst_rtm ps (tp_goal q) with
  | Some E, Some H, Some G => Some {| rp_ext := E; rp_hyps := H; rp_goal := G |}
  | _, _, _ => None
  end.

Fixpoint inst_prems (ps : list bty) (l : list tpremise) : option (list (rpremise srt RSym)) :=
  match l with
  | [] => Some []
  | q :: l' =>
      match inst_prem ps q, inst_prems ps l' with
      | Some q', Some L => Some (q' :: L)
      | _, _ => None
      end
  end.

Definition inst_rule (ps : list bty) (r : rtemplate) : option (rrule srt RSym) :=
  if Nat.eqb (List.length ps) (rt_arity r) && forallb (guard_ok ps) (rt_guards r) then
    match inst_specs ps (rt_ctx r), inst_prems ps (rt_prems r), inst_rtm ps (rt_concl r) with
    | Some C, Some P, Some G => Some {| rr_ctx := C; rr_prems := P; rr_concl := G |}
    | _, _, _ => None
    end
  else None.

Definition rtable : Type := list rtemplate.

(** Une règle brute : un nom de gabarit et des sortes. *)
Definition rname : Type := cname.

Definition rule_of (rt : rtable) (x : rname) : option (rrule srt RSym) :=
  match find (fun r => String.eqb (rt_name r) (fst x)) rt with
  | Some r => inst_rule (snd x) r
  | None => None
  end.

(** ** Gabarits de conversions *)

Record ctemplate : Type := {
  ct_name : string;
  ct_arity : nat;
  ct_guards : list guard;
  ct_ctx : list sspec;
  ct_lhs : rtm tsym;
  ct_rhs : rtm tsym
}.

Definition ctable : Type := list ctemplate.

Definition inst_crule (ps : list bty) (r : ctemplate) : option (rcrule srt RSym) :=
  if Nat.eqb (List.length ps) (ct_arity r) && forallb (guard_ok ps) (ct_guards r) then
    match inst_specs ps (ct_ctx r), inst_rtm ps (ct_lhs r), inst_rtm ps (ct_rhs r) with
    | Some C, Some L, Some R => Some {| rc_ctx := C; rc_lhs := L; rc_rhs := R |}
    | _, _, _ => None
    end
  else None.

Definition crule_of (ct : ctable) (x : rname) : option (rcrule srt RSym) :=
  match find (fun r => String.eqb (ct_name r) (fst x)) ct with
  | Some r => inst_crule (snd x) r
  | None => None
  end.

(** Noms gabarits de règles : un nom et des gabarits de sortes, instanciés
    par les paramètres de sorte d'une règle dérivée. *)
Definition tname : Type := (string * list sexp)%type.

Definition inst_tname (ps : list bty) (x : tname) : option rname :=
  option_map (pair (fst x)) (sinsts ps (snd x)).

(** Instanciation d'un certificat gabarit. *)
Fixpoint inst_cert (ps : list bty) (c : ccert tsym tname) : option (ccert RSym rname) :=
  match c with
  | cc_refl => Some cc_refl
  | cc_rule nm v dir =>
      match inst_tname ps nm, inst_rargs ps v with
      | Some nm', Some v' => Some (cc_rule nm' v' dir)
      | _, _ => None
      end
  | cc_sym c' => option_map cc_sym (inst_cert ps c')
  | cc_trans m c1 c2 =>
      match inst_rtm ps m, inst_cert ps c1, inst_cert ps c2 with
      | Some m', Some c1', Some c2' => Some (cc_trans m' c1' c2')
      | _, _, _ => None
      end
  | cc_cong cs => option_map cc_cong (inst_certs ps cs)
  end
with inst_certs (ps : list bty) (cs : ccerts tsym tname) : option (ccerts RSym rname) :=
  match cs with
  | cc_nil => Some cc_nil
  | cc_cons c cs' =>
      match inst_cert ps c, inst_certs ps cs' with
      | Some c', Some cs'' => Some (cc_cons c' cs'')
      | _, _ => None
      end
  end.

End Table.

End Order.

(** ** Le prélude logique *)

Section Prelude.

Notation v i := (rvar i rnil).
Definition tapp1 (f : nat) (x : rtm tsym) : rtm tsym := rvar f (rcons x rnil).
Definition timp (a b : rtm tsym) : rtm tsym := rsym tImp (rcons a (rcons b rnil)).
Definition tand (a b : rtm tsym) : rtm tsym := rsym tAnd (rcons a (rcons b rnil)).
Definition tor (a b : rtm tsym) : rtm tsym := rsym tOr (rcons a (rcons b rnil)).
Definition ttop : rtm tsym := rsym tTop rnil.
Definition tbot : rtm tsym := rsym tBot rnil.
Definition tall (s : sexp) (body : rtm tsym) : rtm tsym := rsym (tAll s) (rcons body rnil).
Definition tex (s : sexp) (body : rtm tsym) : rtm tsym := rsym (tEx s) (rcons body rnil).
Definition teq (s : sexp) (a b : rtm tsym) : rtm tsym := rsym (tEq s) (rcons a (rcons b rnil)).

Definition prem (E : list sspec) (H : list (rtm tsym)) (G : rtm tsym) : tpremise :=
  {| tp_ext := E; tp_hyps := H; tp_goal := G |}.

Definition rule0 (nm : string) (C : list sspec) (P : list tpremise) (G : rtm tsym) : rtemplate :=
  {| rt_name := nm; rt_arity := 0; rt_guards := []; rt_ctx := C; rt_prems := P; rt_concl := G |}.

Definition rule1 (nm : string) (C : list sspec) (P : list tpremise) (G : rtm tsym) : rtemplate :=
  {| rt_name := nm; rt_arity := 1; rt_guards := []; rt_ctx := C; rt_prems := P; rt_concl := G |}.

Definition oO := sι sOO.
Definition sP := SSpec [sι (sV 0)] sOO.     (* P : [s] → O *)
Definition st := sι (sV 0).                  (* t : s *)

(** Propositionnel : métavariables A = 0, B = 1, C = 2. *)
Definition prop_rules : rtable := [
  rule0 "imp_I" [oO; oO] [prem [] [v 0] (v 1)] (timp (v 0) (v 1));
  rule0 "imp_E" [oO; oO] [prem [] [] (timp (v 0) (v 1)); prem [] [] (v 0)] (v 1);
  rule0 "and_I" [oO; oO] [prem [] [] (v 0); prem [] [] (v 1)] (tand (v 0) (v 1));
  rule0 "and_E1" [oO; oO] [prem [] [] (tand (v 0) (v 1))] (v 0);
  rule0 "and_E2" [oO; oO] [prem [] [] (tand (v 0) (v 1))] (v 1);
  rule0 "or_I1" [oO; oO] [prem [] [] (v 0)] (tor (v 0) (v 1));
  rule0 "or_I2" [oO; oO] [prem [] [] (v 1)] (tor (v 0) (v 1));
  rule0 "or_E" [oO; oO; oO]
        [prem [] [] (tor (v 0) (v 1)); prem [] [v 0] (v 2); prem [] [v 1] (v 2)] (v 2);
  rule0 "top_I" [] [] ttop;
  rule0 "bot_E" [oO] [prem [] [] tbot] (v 0)
].

(** Quantificateurs et égalité, pour une sorte s = paramètre 0 (la garde
    de quantifiabilité est portée par les symboles ∀, ∃, =). *)
Definition quant_rules : rtable := [
  (* ∀I : P = 0 ; sous la variable propre x (indice 0), P devient 1. *)
  rule1 "all_I" [sP] [prem [st] [] (tapp1 1 (v 0))] (tall (sV 0) (tapp1 1 (v 0)));
  (* ∀E : P = 0, t = 1. *)
  rule1 "all_E" [sP; st] [prem [] [] (tall (sV 0) (tapp1 1 (v 0)))] (tapp1 0 (v 1));
  (* ∃I : P = 0, t = 1. *)
  rule1 "ex_I" [sP; st] [prem [] [] (tapp1 0 (v 1))] (tex (sV 0) (tapp1 1 (v 0)));
  (* ∃E : P = 0, C = 1 ; sous x, P = 1 et C = 2. *)
  rule1 "ex_E" [sP; oO]
        [prem [] [] (tex (sV 0) (tapp1 1 (v 0))); prem [st] [tapp1 1 (v 0)] (v 2)] (v 1);
  (* =refl : t = 0. *)
  rule1 "eq_refl" [st] [] (teq (sV 0) (v 0) (v 0));
  (* =subst : P = 0, t = 1, u = 2. *)
  rule1 "eq_subst" [sP; st; st]
        [prem [] [] (teq (sV 0) (v 1) (v 2)); prem [] [] (tapp1 0 (v 1))] (tapp1 0 (v 2))
].

Definition em_rule : rtemplate :=
  rule0 "em" [oO] [] (tor (v 0) (timp (v 0) tbot)).

(** β, pour toute flèche a → b : (λx. t(x)) u ~ t(u) ; t = 0, u = 1, et
    sous x, t = 1. *)
Definition beta_conv : ctemplate :=
  {| ct_name := "beta"; ct_arity := 2; ct_guards := [];
     ct_ctx := [SSpec [sι (sV 0)] (sV 1); sι (sV 0)];
     ct_lhs := rsym (tApp (sV 0) (sV 1))
                 (rcons (rsym (tLam (sV 0) (sV 1)) (rcons (rvar 1 (rcons (v 0) rnil)) rnil))
                 (rcons (v 1) rnil));
     ct_rhs := rvar 0 (rcons (v 1) rnil) |}.

Definition conv_prelude : ctable := [beta_conv].

Definition intuitionistic_prelude : rtable := (prop_rules ++ quant_rules)%list.
Definition classical_prelude : rtable := (intuitionistic_prelude ++ [em_rule])%list.

End Prelude.

(** ** Normalisation forte et confluence de β pour tout système par table *)

Section Meta.

Context (n p : bound) (hO : inb string n p tO = true) (tbl : table).

Theorem table_strong_normalization {Γ s} (t : Terms.tm (Sym n p hO tbl) Γ s) : SN t.
Proof. exact (free_strong_normalization string n p hO (K n p tbl) string_dec t). Qed.

Theorem table_confluence {Γ s} (t t1 t2 : Terms.tm (Sym n p hO tbl) Γ s) :
  reds t t1 -> reds t t2 -> exists t3, reds t1 t3 /\ reds t2 t3.
Proof. exact (free_confluence string n p hO (K n p tbl) string_dec t t1 t2). Qed.

End Meta.

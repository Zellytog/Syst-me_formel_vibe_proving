(** * Le noyau de l'assistant : vérification d'une théorie décrite par tables

    Le front-end émet des jugements et des preuves sur des **gabarits clos**
    (symboles [tsym] dont les sortes sont écrites sans variable) et des noms
    de règles (nom de gabarit, sortes). Le noyau instancie ces gabarits
    ([inst_rtm] avec la liste de paramètres vide), puis appelle le
    vérificateur de [Check.v] avec la famille de règles [rule_of].

    La correction ([kcheck_sound]) conclut à [kprovable], qui se lit :
    « le jugement s'élabore, et il est dérivable dans la théorie ». C'est
    l'énoncé des théorèmes dans les fichiers Rocq générés. *)

From Stdlib Require Import List String Bool.
Import ListNotations.
From SF.Syntax Require Import Spec Terms.
From SF.Calculus Require Import System.
From SF.Logic Require Import Judgment.
From SF.Functional Require Import Graded.
From SF.Free Require Import Free.
From SF.Checker Require Import Raw Check.
From SF.Assistant Require Import TableSig.

Section Kernel.

Context (n p : bound) (hO : inb string n p tO = true).
Context (tbl : table) (rt : rtable).

Local Notation srt := (srt string n p).
Local Notation Sym := (Sym n p hO tbl).
Local Notation RSym := (RSym n p hO tbl).
Local Notation PO := (sO (S := string) (n := n) (p := p) hO).

(** Le système de calcul et ses certificats (phase 2 : certificats de
    réécriture ; en attendant, n'importe quelle interface correcte). *)
Context (C : system Sym) (Cert : Type).
Context (cert_check : forall Γ, Cert -> form Sym PO Γ -> form Sym PO Γ -> bool).
Context (cert_sound : forall Γ c (φ ψ : form Sym PO Γ),
            cert_check Γ c φ ψ = true -> conv C φ ψ).

Local Notation rproof := (rproof RSym Cert rname).
Local Notation tproof := (Check.rproof tsym Cert rname).

(** Instanciation d'une preuve gabarit (sans paramètre de sorte). *)
Fixpoint inst_proof (π : tproof) : option rproof :=
  match π with
  | pax k => Some (pax k)
  | pconv c ψ π' =>
      match inst_rtm n p hO tbl [] ψ, inst_proof π' with
      | Some ψ', Some π'' => Some (pconv c ψ' π'')
      | _, _ => None
      end
  | prule i v ps =>
      match inst_rargs n p hO tbl [] v, inst_proofs ps with
      | Some v', Some ps' => Some (prule i v' ps')
      | _, _ => None
      end
  end
with inst_proofs (ps : Check.rproofs tsym Cert rname) : option (Check.rproofs RSym Cert rname) :=
  match ps with
  | pnil => Some pnil
  | pcons π ps' =>
      match inst_proof π, inst_proofs ps' with
      | Some π', Some ps'' => Some (pcons π' ps'')
      | _, _ => None
      end
  end.

Local Notation rule_of := (rule_of n p hO tbl rt).
Local Notation elab_forms := (elab_forms Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO).
Local Notation elab_form := (elab_form Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO).

(** La famille de règles de la théorie. *)
Definition KR := Rfam Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl) PO rname rule_of.

(** Le jugement (gabarit) Γ | Ξ ⊢ φ est dérivable. *)
Definition kprovable (Γ : ctx srt) (Ξ : list (rtm tsym)) (φ : rtm tsym) : Prop :=
  match inst_rtms n p hO tbl [] Ξ, inst_rtm n p hO tbl [] φ with
  | Some Ξr, Some φr =>
      match elab_forms Γ Ξr, elab_form Γ φr with
      | Some Ξ', Some φ' => deriv C PO KR Γ Ξ' φ'
      | _, _ => False
      end
  | _, _ => False
  end.

Definition kcheck (Γ : ctx srt) (Ξ : list (rtm tsym)) (φ : rtm tsym) (π : tproof) : bool :=
  match inst_rtms n p hO tbl [] Ξ, inst_rtm n p hO tbl [] φ, inst_proof π with
  | Some Ξr, Some φr, Some πr =>
      check_judgment Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl)
        (rsym_eq_dec n p hO tbl) (renc n p hO tbl) PO Cert cert_check rname rule_of Γ Ξr φr πr
  | _, _, _ => false
  end.

Theorem kcheck_sound Γ Ξ φ π : kcheck Γ Ξ φ π = true -> kprovable Γ Ξ φ.
Proof.
  unfold kcheck, kprovable.
  destruct (inst_rtms n p hO tbl [] Ξ) as [Ξr|]; [|discriminate].
  destruct (inst_rtm n p hO tbl [] φ) as [φr|]; [|discriminate].
  destruct (inst_proof π) as [πr|]; [|discriminate].
  intros H.
  pose proof (check_judgment_sound Sym (sdec n p) RSym (rspec n p hO tbl) (rsym_of n p hO tbl)
                (rsym_eq_dec n p hO tbl) (renc n p hO tbl) (renc_spec n p hO tbl)
                (renc_sym n p hO tbl) C PO Cert cert_check cert_sound rname rule_of
                Γ Ξr φr πr H) as [Ξ' [φ' [E1 [E2 D]]]].
  unfold elab_forms, elab_form in *. rewrite E1, E2. exact D.
Qed.

End Kernel.

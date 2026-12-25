(** * Abréviations pour les fichiers générés par [sfc] (phase 7)

    Des fonctions transparentes qui construisent les données du noyau à
    partir de listes, pour que les fichiers générés restent lisibles :
    [sc "add" [a; b]] est [rsym (tConst "add" []) (rcons a (rcons b rnil))].
    Elles se déplient en ces données ; elles n'ajoutent rien à la base de
    confiance. *)

From Stdlib Require Import List String.
Import ListNotations.
From SF.Checker Require Import Raw Check Conv.
From SF.Assistant Require Import TableSig Kernel.

(** Termes : variables, constantes, λ et application objet (les
    connecteurs, quantificateurs et l'égalité sont ceux de [TableSig] :
    [timp], [tand], [tor], [ttop], [tbot], [tall], [tex], [teq]). *)
Definition ra (l : list (rtm tsym)) : rargs tsym := fold_right (@rcons tsym) (@rnil tsym) l.
Definition var (i : nat) (l : list (rtm tsym)) : rtm tsym := rvar i (ra l).
Definition sc (c : string) (l : list (rtm tsym)) : rtm tsym := rsym (tConst c []) (ra l).
Definition scp (c : string) (ps : list sexp) (l : list (rtm tsym)) : rtm tsym :=
  rsym (tConst c ps) (ra l).
Definition tlam (a b : sexp) (body : rtm tsym) : rtm tsym := rsym (tLam a b) (ra [body]).
Definition tapp (a b : sexp) (f u : rtm tsym) : rtm tsym := rsym (tApp a b) (ra [f; u]).

(** Certificats. *)
Notation tcert := (ccert tsym tname).
Definition crule (nm : tname) (v : list (rtm tsym)) (dir : bool) : tcert := cc_rule nm (ra v) dir.
Definition ccong (l : list tcert) : tcert := cc_cong (fold_right (@cc_cons tsym tname) (@cc_nil tsym tname) l).

(** Preuves. *)
Definition pr (nm : tname) (v : list (rtm tsym)) (ps : list tproof) : tproof :=
  prule nm (ra v) (fold_right pcons pnil ps).

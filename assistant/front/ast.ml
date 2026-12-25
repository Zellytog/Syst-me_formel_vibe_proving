(* Syntaxe abstraite des fichiers sources (voir assistant/doc/grammaire.md). *)

type name = Loc.t * string

(* Sortes : sortes de base, O, variables de sorte, flèche objet. *)
type ty = { tyloc : Loc.t; ty : ty_desc }
and ty_desc = TyName of string | TyArr of ty * ty

(* Spécifications : [σ₁, …, σₖ] -> ty, ou une sorte seule. *)
type spec = { sloc : Loc.t; sargs : spec list; sres : ty }

type term = { loc : Loc.t; t : tdesc }
and tdesc =
  | Var of string * ty list option * arg list option
      (* x, x(a…), c, c{τ…}, c(a…), c{τ…}(a…) *)
  | Fun of name * ty * term
  | App of term * term
  | Top
  | Bot
  | Imp of term * term
  | And of term * term
  | Or of term * term
  | Not of term
  | Iff of term * term
  | All of name * ty * term
  | Ex of name * ty * term
  | Eq of term * term

(* Un argument : un terme, éventuellement sous des lieurs « x y. t ». *)
and arg = { binders : name list; body : term }

type guard = GData of ty | GQuant of ty

(* (x y : spec) : une liste de métavariables ou de paramètres. *)
type binder = name * spec

(* Une hypothèse, éventuellement nommée « h : φ ». *)
type hyp = name option * term

(* Prémisse de règle : [x : τ, …] h₁, …, hₖ |- but. *)
type premise = { pext : (name * ty) list; phyps : term list; pgoal : term }

type proof = { ploc : Loc.t; p : pdesc }
and pdesc =
  | PName of string * ty list option * inst list option * branch list option
      (* h, ou R{τ…}[inst…](p…) *)
  | PConv of term * proof
and inst = IArg of arg | IWild of Loc.t
and branch = { bnames : name list; bproof : proof }

type bound = BFin of int | BOmega

type def_r = { name : name; params : name list; args : binder list; ty : ty;
               body : term; guards : guard list }

type theorem_r = { name : name; params : name list; mvars : binder list;
                   ctx : (name * ty) list; hyps : hyp list;
                   lprems : (string * premise) list;   (* prémisses locales nommées *)
                   concl : term; proof : proof; guards : guard list }

type decl =
  | DSort of name
  | DSymbol of { name : name; params : name list; spec : spec; guards : guard list }
  | DConv of { name : name; params : name list; mvars : binder list;
               lhs : term; rhs : term; guards : guard list;
               cproof : (proof * proof) option }
      (* dans un formal : conversion modulo, prouvée par ⇔ (lhs ⊢ rhs ; rhs ⊢ lhs) *)
  | DOrder of Loc.t * bound * bound
  | DLogic of Loc.t * bool                          (* classique ? *)
  | DDef of def_r
  | DAxiom of { name : name; params : name list; mvars : binder list;
                stmt : term; guards : guard list }
  | DRule of { name : name; params : name list; mvars : binder list;
               prems : premise list; pnames : name option list; concl : term;
               guards : guard list; rproof : proof option }
  | DTheorem of theorem_r

type kind = KSig | KTheory | KFormal | KTranslate

type file = {
  path : string;
  kind : kind;
  fname : name;              (* le nom déclaré : sig Arith *)
  on_ : name option;         (* theory … on S ; formal … on T ; translate … to T₂ *)
  from_ : name option;       (* translate … from T₁ *)
  parents : name list;       (* extends (sig, theory), uses (formal), transports (translate) *)
  decls : decl list;
}

let kind_name = function
  | KSig -> "sig" | KTheory -> "theory" | KFormal -> "formal" | KTranslate -> "translate"

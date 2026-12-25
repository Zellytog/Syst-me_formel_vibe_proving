(* La grammaire des fichiers .sig, .theory et .formal (voir aussi
   assistant/doc/grammaire.md, qui en donne le sens).

   Deux jetons « ( » : LPAREN_ARGS est une parenthèse collée à un nom ou à
   « } » (les arguments d'un symbole ou d'une variable : succ(x), rec{N}(…)),
   LPAREN une parenthèse ordinaire (regroupement, application objet f (x)).
   Les mots-clés sont réservés ; data, quant, intuitionistic, classical et
   omega sont des identificateurs reconnus selon leur place. *)

%{
open Ast

let loc (p : Lexing.position) : Loc.t =
  { Loc.file = p.pos_fname; line = p.pos_lnum; col = p.pos_cnum - p.pos_bol + 1 }

let mk p t = { loc = loc p; t }

let err p fmt = Printf.ksprintf (fun s -> raise (Loc.Error (loc p, s))) fmt

(* Les lieurs « x y. t » d'un argument sont lus comme l'application objet
   « x y », puis relus comme une liste de noms. *)
let rec binders_of (t : term) : name list =
  match t.t with
  | Var (x, None, None) -> [(t.loc, x)]
  | App (f, { t = Var (x, None, None); loc }) -> binders_of f @ [(loc, x)]
  | _ -> raise (Loc.Error (t.loc, "lieurs attendus avant « . » (« x₁ … xₖ. t »)"))
%}

%token <string> IDENT
%token <int> INT
%token TRANSLATE FROM TO TRANSPORTS
%token SIG THEORY FORMAL EXTENDS ON USES SORT SYMBOL CONV WHERE ORDER LOGIC
%token DEF AXIOM RULE THEOREM PROOF QED FORALL EXISTS FUN BY TRUE FALSE
%token LPAREN LPAREN_ARGS RPAREN LBRACK RBRACK LBRACE RBRACE
%token COMMA DOT COLON SEMI UNDERSCORE BACKSLASH
%token ARROW      (* -> *)
%token IFF        (* <-> *)
%token AND        (* /\ *)
%token OR         (* \/ *)
%token NOT        (* ~ *)
%token EQ         (* = *)
%token TURNSTILE  (* |- *)
%token LONGARROW  (* ==> *)
%token LEADSTO    (* ~> *)
%token DEFEQ      (* := *)
%token EOF

%start <Ast.kind * Ast.name * Ast.name option * Ast.name option * Ast.name list * Ast.decl list> file

%%

(* ---------------------------------------------------------------- *)
(* Fichiers *)

file:
  | h = header ds = decl* EOF
    { let (k, n, o, fr, ps) = h in (k, n, o, fr, ps, ds) }

header:
  | SIG n = ident ps = loption(preceded(EXTENDS, names))
    { (KSig, n, None, None, ps) }
  | THEORY n = ident ON s = ident ps = loption(preceded(EXTENDS, names))
    { (KTheory, n, Some s, None, ps) }
  | FORMAL n = ident ON t = ident ps = loption(preceded(USES, names))
    { (KFormal, n, Some t, None, ps) }
  | TRANSLATE n = ident FROM t1 = ident TO t2 = ident ps = loption(preceded(TRANSPORTS, names))
    { (KTranslate, n, Some t2, Some t1, ps) }

names: l = separated_nonempty_list(COMMA, ident) { l }

ident: x = IDENT { (loc $startpos, x) }

lp: LPAREN | LPAREN_ARGS { () }

(* ---------------------------------------------------------------- *)
(* Déclarations *)

decl:
  (* sig *)
  | SORT n = ident
    { DSort n }
  | SYMBOL n = ident ps = params COLON s = spec gs = guards
    { DSymbol { name = n; params = ps; spec = s; guards = gs } }
  | CONV n = ident ps = params mv = binders COLON l = term LEADSTO r = term gs = guards
      pr = option(delimited(PROOF, separated_pair(proof, SEMI, proof), QED))
    { DConv { name = n; params = ps; mvars = mv; lhs = l; rhs = r; guards = gs; cproof = pr } }
  (* theory *)
  | ORDER lp n = bound COMMA p = bound RPAREN
    { DOrder (loc $startpos, n, p) }
  | LOGIC x = IDENT
    { match x with
      | "intuitionistic" -> DLogic (loc $startpos, false)
      | "classical" -> DLogic (loc $startpos, true)
      | _ -> err $startpos(x) "logique inconnue « %s » (intuitionistic ou classical)" x }
  | AXIOM n = ident ps = params mv = binders COLON f = term gs = guards
    { DAxiom { name = n; params = ps; mvars = mv; stmt = f; guards = gs } }
  | RULE n = ident ps = params mv = binders COLON
      prs = separated_list(SEMI, npremise) LONGARROW c = term gs = guards
      pr = option(delimited(PROOF, proof, QED))
    { DRule { name = n; params = ps; mvars = mv; prems = List.map snd prs;
              pnames = List.map fst prs; concl = c; guards = gs; rproof = pr } }
  (* theory et formal *)
  | DEF n = ident ps = params a = binders COLON t = ty DEFEQ b = term gs = guards
    { DDef ({ name = n; params = ps; args = a; ty = t; body = b; guards = gs } : def_r) }
  (* formal *)
  | THEOREM n = ident ps = params mv = binders COLON st = statement gs = guards
      PROOF p = proof QED
    { let (ctx, hs, c) = st in
      DTheorem ({ name = n; params = ps; mvars = mv; ctx; hyps = hs; lprems = []; concl = c;
                  proof = p; guards = gs } : theorem_r) }

(* paramètres de sorte : {s, t} *)
params:
  | ps = loption(delimited(LBRACE, separated_list(COMMA, ident), RBRACE)) { ps }

(* métavariables ou paramètres : (x y : σ) (z : σ') … *)
binders:
  | bs = binder_group* { List.concat bs }

binder_group:
  | lp xs = ident+ COLON s = spec RPAREN { List.map (fun x -> (x, s)) xs }

(* x y : τ, z : τ' *)
typed_names:
  | gs = separated_nonempty_list(COMMA, typed_group) { List.concat gs }

typed_group:
  | xs = ident+ COLON t = ty { List.map (fun x -> (x, t)) xs }

guards:
  | gs = loption(preceded(WHERE, separated_nonempty_list(COMMA, guard))) { gs }

guard:
  | g = IDENT t = ty_atom
    { match g with
      | "data" -> GData t
      | "quant" -> GQuant t
      | _ -> err $startpos(g) "garde inconnue « %s » (data ou quant)" g }

bound:
  | k = INT { BFin k }
  | x = IDENT
    { match x with
      | "omega" | "ω" -> BOmega
      | _ -> err $startpos "borne attendue (entier ou omega), « %s » trouvé" x }

(* prémisse éventuellement nommée : p : [x : τ, …] h₁, …, hₖ |- but *)
npremise:
  | x = ident COLON p = premise { (Some x, p) }
  | p = premise { (None, p) }

(* prémisse de règle : [x : τ, …] h₁, …, hₖ |- but *)
premise:
  | LBRACK e = loption(typed_names) RBRACK hs = separated_list(COMMA, term) TURNSTILE g = term
    { { pext = e; phyps = hs; pgoal = g } }
  | hs = separated_list(COMMA, term) TURNSTILE g = term
    { { pext = []; phyps = hs; pgoal = g } }

(* énoncé de théorème : [x : τ, …] h₁, … |- φ, ou φ *)
statement:
  | LBRACK c = loption(typed_names) RBRACK hs = loption(hyps) TURNSTILE f = term
    { (c, hs, f) }
  | TURNSTILE f = term
    { ([], [], f) }
  | hs = hyps TURNSTILE f = term
    { ([], hs, f) }
  | h = hyp
    { match h with
      | (None, f) -> ([], [], f)
      | (Some (l, _), _) -> raise (Loc.Error (l, "hypothèse nommée sans « |- »")) }

hyps: hs = separated_nonempty_list(COMMA, hyp) { hs }

(* une hypothèse, éventuellement nommée : h : φ *)
hyp:
  | x = ident COLON f = term { (Some x, f) }
  | f = term { (None, f) }

(* ---------------------------------------------------------------- *)
(* Sortes et spécifications *)

ty:
  | a = ty_atom ARROW b = ty { { tyloc = a.tyloc; ty = TyArr (a, b) } }
  | a = ty_atom { a }

ty_atom:
  | x = IDENT { { tyloc = loc $startpos; ty = TyName x } }
  | lp t = ty RPAREN { t }

(* [σ₁, …, σₖ] -> τ, ou τ *)
spec:
  | LBRACK a = separated_list(COMMA, spec) RBRACK ARROW r = ty
    { { sloc = loc $startpos; sargs = a; sres = r } }
  | r = ty
    { { sloc = loc $startpos; sargs = []; sres = r } }

(* ---------------------------------------------------------------- *)
(* Termes et formules, de la priorité la plus faible à la plus forte :
   forall, exists, fun ; <-> (non associatif) ; -> (à droite) ; \/ et /\
   (à droite) ; ~ ; = (non associatif) ; application objet (à gauche).

   Les quantificateurs et fun portent aussi loin que possible à droite :
   sans parenthèses, ils ne peuvent figurer qu'en dernière position. D'où
   deux versions de chaque niveau : X_q, qui peut finir par un
   quantificateur (opérande de droite, ou terme entier), et X, qui ne le
   peut pas (opérande de gauche). *)

term:
  | a = imp IFF b = imp_q { mk $startpos (Iff (a, b)) }
  | f = imp_q { f }

quant:
  | FUN x = ident COLON a = ty DOT b = term
    { mk $startpos (Fun (x, a, b)) }
  | FORALL xs = ident+ COLON a = ty COMMA b = term
    { List.fold_right (fun x b -> mk $startpos (All (x, a, b))) xs b }
  | EXISTS xs = ident+ COLON a = ty COMMA b = term
    { List.fold_right (fun x b -> mk $startpos (Ex (x, a, b))) xs b }

imp_q:
  | a = disj ARROW b = imp_q { mk $startpos (Imp (a, b)) }
  | f = disj_q { f }

disj_q:
  | a = conj OR b = disj_q { mk $startpos (Or (a, b)) }
  | f = conj_q { f }

conj_q:
  | a = neg AND b = conj_q { mk $startpos (And (a, b)) }
  | f = neg_q { f }

neg_q:
  | NOT a = neg_q { mk $startpos (Not a) }
  | f = eq { f }
  | q = quant { q }

imp:
  | a = disj ARROW b = imp { mk $startpos (Imp (a, b)) }
  | f = disj { f }

disj:
  | a = conj OR b = disj { mk $startpos (Or (a, b)) }
  | f = conj { f }

conj:
  | a = neg AND b = conj { mk $startpos (And (a, b)) }
  | f = neg { f }

neg:
  | NOT a = neg { mk $startpos (Not a) }
  | f = eq { f }

(* = : non associatif *)
eq:
  | a = app EQ b = app { mk $startpos (Eq (a, b)) }
  | a = app { a }

(* application objet, à gauche : f x y *)
app:
  | f = app a = atom { mk $startpos (App (f, a)) }
  | a = atom { a }

atom:
  | LPAREN t = term RPAREN { t }
  | TRUE { mk $startpos Top }
  | FALSE { mk $startpos Bot }
  (* x, c{τ…}, c(a…), c{τ…}(a…) *)
  | x = IDENT ts = option(ty_args) a = option(args)
    { mk $startpos (Var (x, ts, a)) }

ty_args:
  | LBRACE ts = separated_list(COMMA, ty) RBRACE { ts }

args:
  | LPAREN_ARGS a = separated_list(COMMA, arg) RPAREN { a }

(* un argument, éventuellement sous des lieurs : t, ou x₁ … xₖ. t *)
arg:
  | t = term { { binders = []; body = t } }
  | b = app DOT t = term { { binders = binders_of b; body = t } }

(* ---------------------------------------------------------------- *)
(* Preuves *)

proof:
  | LPAREN p = proof RPAREN
    { p }
  | CONV f = term BY p = proof
    { { ploc = loc $startpos; p = PConv (f, p) } }
  (* h, ou R{τ…}[inst…](branche…) *)
  | x = IDENT ts = option(ty_args) is = option(insts) bs = option(branches)
    { { ploc = loc $startpos; p = PName (x, ts, is, bs) } }

insts:
  | LBRACK is = separated_list(COMMA, inst) RBRACK { is }

inst:
  | UNDERSCORE { IWild (loc $startpos) }
  | a = arg { IArg a }

branches:
  | lp bs = separated_list(COMMA, branch) RPAREN { bs }

(* \x y h. π : variables propres et hypothèses de la prémisse *)
branch:
  | BACKSLASH xs = ident+ DOT p = proof { { bnames = xs; bproof = p } }
  | p = proof { { bnames = []; bproof = p } }

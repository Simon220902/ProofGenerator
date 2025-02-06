module ProofSyntax

type VarName = string
type FunName = string
type ConstName = string
type PredName = string

type Term =
  | Var of VarName
  | Fun of FunName * (Term list)
  | Const of ConstName

type Formula =
  | Top | Bot
  | Neg of Formula
  | Con of Formula * Formula
  | Dis of Formula * Formula
  | Imp of Formula * Formula
  | Pred of PredName * (Term list)
  | All of VarName * Formula
  | Exi of VarName * Formula
  | Eq  of Term * Term

let rec ppTerm = function
  | Var vn -> vn
  | Fun (fn, terms) -> sprintf "%s(%s)" fn (String.concat "," (List.map ppTerm terms))
  | Const cn -> cn

and ppFormula = function
  | Top -> "┬"
  | Bot -> "┴"
  | Neg f -> sprintf "~(%s)" (ppFormula f)
  | Con (f1, f2) -> sprintf "(%s /\\ %s)" (ppFormula f1) (ppFormula f2)
  | Dis (f1, f2) -> sprintf "(%s \\/ %s)" (ppFormula f1) (ppFormula f2)
  | Imp (f1, f2) -> sprintf "(%s => %s)" (ppFormula f1) (ppFormula f2)
  | Pred (pn, terms) ->
    if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
    else pn
  | All (x, f) -> sprintf "∀%s.%s" x (ppFormula f)
  | Exi (x, f) -> sprintf "∃%s.%s" x (ppFormula f)
  | Eq  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)

type Assumption = Formula

// Some proof tree
type Proof =
  // Intuitionistic Propositional Rules
  | Assumption of Assumption
  | ConE1 of Proof
  | ConE2 of Proof
  | ConI  of Proof * Proof
  | DisE  of Proof * Proof * Proof
  | DisI1 of Proof * Formula
  | DisI2 of Formula * Proof 
  | ImpE  of Proof * Proof
  | ImpI  of Assumption * Proof
  | NegE  of Proof * Proof
  | NegI  of Assumption * Proof
  | BotE  of Proof * Formula
  // Classic Propositional Rules
  // | LEM of Formula
  // | PBC of Assumption * Proof
  // | MT of Proof * Proof
  // | DblNegI of Proof
  | DblNegE of Proof
  // Intuitionistic First-Order Rules
  | ExiE  of Proof * (VarName * Proof)      // Gamma |- Exi x. P ; (x' ; Gamma,P[x'/x] |- Q)  ==>  Q
  | ExiI  of Proof * Term * VarName         // Gamma |- P[x'/x] ; x' ; x                      ==>  Exi x.P
  | AllE  of Proof * Term                   // Gamma |- All x. P ; t                          ==>  P[t/x]
  | AllI  of (VarName * Proof) * VarName    // (x' ; Gamma |- P[x'/x]) ; x                    ==>  All x. P
  | EqI   of Term                           // t                                              ==>  t = t
  | EqE   of Proof * Proof * Formula        // Gamma |- t1 = t2 ; Gamma |- P[t1/x] ; P[t2/x]  ==>  P[t2/x]

//                  antecedents |- succedent by proof
type ProofSchema = Set<Formula> * Formula * Proof
  // Sequent, natural deduction proof (some tree structure of proof rules, with top level giving antecedent)

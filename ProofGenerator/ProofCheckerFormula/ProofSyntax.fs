module ProofSyntax

type Name = string
type VarName = string
type FunName = string
type PredName = string
type AssumpName = string
type arity = int

type Term =
  | Var of VarName
  | Fun of FunName * (Term list)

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

let precedence = function
  | Top | Bot | Pred _ -> 5
  | Neg _ -> 4
  | Eq _ -> 3
  | Con _ -> 2
  | Dis _ -> 2
  | Imp _ -> 1
  | All _ | Exi _ -> 0

type Pos = | Left | Right

let rec ppTerm = function
  | Var vn -> vn
  | Fun (fn, []) -> fn
  | Fun (fn, terms) -> sprintf "%s(%s)" fn (String.concat "," (List.map ppTerm terms))

let ppFormula f =
  let rec ppFormulaHelper f i =
    let ppF = addNecessaryParen (i+1) f
    match f with
    | Top -> "⊤"
    | Bot -> "⊥"
    | Neg f' -> sprintf "¬%s" (ppF f' Right)
    | Con (f1, f2) -> sprintf "%s ⋀ %s" (ppF f1 Left) (ppF f2 Right)
    | Dis (f1, f2) -> sprintf "%s ⋁ %s" (ppF f1 Left) (ppF f2 Right)
    | Imp (f1, f2) -> sprintf "%s → %s" (ppF f1 Left) (ppF f2 Right)
    | Pred (pn, terms) ->
      if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
      else pn
    | All (x, f) -> sprintf "∀%s. %s" x (ppF f Right)
    | Exi (x, f) -> sprintf "∃%s. %s" x (ppF f Right)
    | Eq  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)

  and addNecessaryParen i outer_f inner_f pos= 
    let outer_p = precedence outer_f
    let inner_p = precedence inner_f
    let str = ppFormulaHelper inner_f i
    match inner_f with
      | All _ | Exi _ -> 
        if pos = Right && i = 1 then str
        else "(" + str + ")"
      | Imp _ -> if inner_p < outer_p || inner_p = outer_p && pos = Left then "(" + str + ")" else str // p => q => r, Imp(p, Imp(q,r))
      | Con _ -> 
        match outer_f with
        | Con _ -> str
        | _ -> if inner_p <= outer_p then "(" + str + ")" else str
      | Dis _ -> 
        match outer_f with
        | Dis _ -> str
        | _ -> if inner_p <= outer_p then "(" + str + ")" else str
      | _ -> if inner_p <= outer_p then "(" + str + ")" else str
  
  ppFormulaHelper f 0


// Some proof tree
type Proof =
  // Intuitionistic Propositional Rules
  | Assumption of AssumpName // The active assumptions now work as a stack.
  | ConE1 of Proof
  | ConE2 of Proof
  | ConI  of Proof * Proof
  | DisE  of Proof * (AssumpName * Proof) * (AssumpName * Proof)
  | DisI1 of Proof * Formula
  | DisI2 of Formula * Proof 
  | ImpE  of Proof * Proof
  | ImpI  of (AssumpName * Formula) * Proof
  | NegE  of Proof * Proof
  | NegI  of (AssumpName * Formula) * Proof
  | BotE  of Proof * Formula
  // Classic Propositional Rules
  | PBC   of (AssumpName * Formula) * Proof
  // Intuitionistic First-Order Rules
  | ExiE  of AssumpName * Proof * (VarName * Proof)                // PAssumpName ; Gamma |- Exi x. P ; (x' ; Gamma,P[x'/x] |- Q)  ==>  Q
  | ExiI  of Formula * Proof * Term * VarName         // P ; Gamma |- P[x'/x] ; x' ; x                  ==>  Exi x.P
  | AllE  of Proof * Term                             // Gamma |- All x. P ; t                          ==>  P[t/x]
  | AllI  of (VarName * Proof) * VarName              // (x' ; Gamma |- P[x'/x]) ; x                    ==>  All x. P
  | EqI   of Term                                     // t                                              ==>  t = t
  | EqE   of (Formula * VarName) * Proof * Proof      // (P ; x) ; Gamma |- t1 = t2 ; Gamma |- P[t1/x]  ==>  P[t2/x]

type PredOrFun = PredType | FunType
//                  antecedents |- succedent by proof
type ProofSchema = Map<Name, PredOrFun * arity> * Map<AssumpName, Formula> * Formula * Proof
// Sequent, natural deduction proof (some tree structure of proof rules, with top level giving antecedent)

let ppSequent (antecedents : Map<AssumpName, Formula>) (succedent : Formula) =
  let antecedents_str =
    let antecedents_formulas = Map.toList antecedents |> List.map snd |> List.map ppFormula
    if antecedents_formulas.Length > 0 then sprintf "%s " (String.concat "," antecedents_formulas)
    else ""
  sprintf "%s⊢ %s" antecedents_str (ppFormula succedent)
  



// Macros for other rules:

let MT (imp_LHS : Formula) (imp_proof : Proof) (neg_RHS_proof : Proof) : Proof =
   NegI (("MT_imp_LHS", imp_LHS), NegE (ImpE (imp_proof, Assumption "MT_imp_LHS"), neg_RHS_proof))
   
let DblNegE (phi : Formula) (neg_neg_proof : Proof) =
  PBC (("DblNegE_assump", Neg (phi)), NegE (Assumption "DblNegE_assump", neg_neg_proof))

let LEM (phi : Formula) =
  let l3 = DisI1 (Assumption "LEM_phi_assump", Neg phi)
  let l4 = NegE (l3, Assumption "LEM_neg_LEM_assump")
  let l5 = NegI (("LEM_phi_assump", phi), l4)
  let l6 = DisI2 (phi, l5)
  let l7 = NegE (l6, Assumption "LEM_neg_LEM_assump")
  let l8 = NegI (("LEM_neg_LEM_assump", Neg (Dis (phi, Neg phi))), l7)
  DblNegE (Dis (phi, (Neg phi))) l8


let DblNegI (phi : Formula) (proof : Proof) =
  NegI (("DblNegI_assump", Neg (phi)), NegE (proof, Assumption "DblNegI_assump"))
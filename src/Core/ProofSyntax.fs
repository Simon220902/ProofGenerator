module ProofSyntax

type Name = string
type VarName = string
type FunName = string
type PredName = string
type AssumpName = string
type arity = int

type Sort = 
  | Unit
  // Could expanded with | Integer of int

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
  | All of (VarName * Sort) * Formula
  | Exi of (VarName * Sort) * Formula
  | Eq  of Term * Term

type associativity = NonAssociative | LeftAssociative | RightAssociative

type Pos = | Left | Right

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
  | TopI
  | Cut   of Proof * (AssumpName * Formula * Proof)   // Gamma |- A ; Gamma, A |- B ==> B  
  // Classic Propositional Rules
  | PBC   of (AssumpName * Formula) * Proof
  // Intuitionistic First-Order Rules
  | ExiE  of AssumpName * Proof * (VarName * Proof)   // PAssumpName ; Gamma |- Exi x. P ; (x' ; Gamma,P[x'/x] |- Q)  ==>  Q
  | ExiI  of Formula * Proof * Term * VarName         // P ; Gamma |- P[x'/x] ; x' ; x                  ==>  Exi x.P
  | AllE  of Proof * Term                             // Gamma |- All x. P ; t                          ==>  P[t/x]
  | AllI  of ((VarName * Sort) * Proof) * VarName              // (x' ; Gamma |- P[x'/x]) ; x                    ==>  All x. P
  | EqI   of Term                                     // t                                              ==>  t = t
  | EqE   of (Formula * VarName) * Proof * Proof      // (P ; x) ; Gamma |- t1 = t2 ; Gamma |- P[t1/x]  ==>  P[t2/x]
  
  // Proof_A     ImpI(Assume A, Proof_B_Assuming_A)
  // Gamma |- A, Gamma |- A => B
  // --------------------------- ImpE
  //         Gamma |- B

  //   G |- A   G,A |- B
  //   -----------------
  //        G |- B


type PredOrFun = PredType | FunType

//                  antecedents |- succedent by proof
type ProofSchema = Map<Name, Option<Sort> * List<Sort>> * Map<VarName, Sort> * Map<AssumpName, Formula> * Formula * Proof

// type NewProofSchema = Map<Name, Option<Sort> * List<Sort>> * Map<VarName, Sort> * Map<AssumpName, Formula> * Formula * Proof
// Sequent, natural deduction proof (some tree structure of proof rules, with top level giving antecedent)

let rec ppTerm = function
  | Var vn -> vn
  | Fun (fn, []) -> fn
  | Fun (fn, terms) -> sprintf "%s(%s)" fn (String.concat "," (List.map ppTerm terms))

let ppFormula f =
  let rec ppFormulaHelper f =
    let ppF = addNecessaryParen f
    match f with
    | Top -> "⊤"
    | Bot -> "⊥"
    | Neg (Eq  (t1, t2)) -> sprintf "%s ≠ %s" (ppTerm t1) (ppTerm t2)
    | Neg f' -> sprintf "¬%s" (ppF f' Right)
    | Con (f1, f2) -> sprintf "%s ∧ %s" (ppF f1 Left) (ppF f2 Right) //⋀ ∧
    | Dis (f1, f2) -> sprintf "%s ∨ %s" (ppF f1 Left) (ppF f2 Right) //⋁ ∨
    | Imp (f1, f2) -> sprintf "%s → %s" (ppF f1 Left) (ppF f2 Right) 
    | Pred (pn, terms) ->
      if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
      else pn
    | All (x, f) -> sprintf "∀%s. %s" (fst x) (ppF f Right)
    | Exi (x, f) -> sprintf "∃%s. %s" (fst x) (ppF f Right)
    | Eq  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)

  (*
  Convention 1.3¬ binds more tightly than ∨ and ∧, and the latter two
  bind more tightly than→. Implication → is right-associative: expressions of
  the form p → q → r denote p → (q → r).

  Convention 2.4 For convenience, we retain the usual binding priorities
  agreed upon in Convention 1.3 and add that ∀y and ∃y bind like¬. Thus,
  the order is:
  r ¬, ∀y and ∃y bind most tightly;
  r then ∨ and ∧;
  r then →, which is right-associative.


  (P /\ Q) /\ R
  *)

  and addNecessaryParen outer_f inner_f pos = 
    let precedence = function
      | Top | Bot | Pred _ -> 5
      | Eq _ -> 4
      | Neg _ -> 3
      | All _ | Exi _ -> 3
      | Con _ -> 2
      | Dis _ -> 2
      | Imp _ -> 1
    let associativity = function
      | Top | Bot | Pred _ -> NonAssociative
      | Neg _ -> NonAssociative 
      | Eq _ -> RightAssociative
      | Con _ -> LeftAssociative
      | Dis _ -> LeftAssociative
      | Imp _ -> RightAssociative
      | All _ | Exi _ -> NonAssociative
    let same_connective f1 f2 =
      match (f1, f2) with
      | (Neg _, Neg _) | (Con _, Con _)
      | (Dis _, Dis _) | (Imp _, Imp _) -> true
      | _ -> false
    let outer_p = precedence outer_f
    let inner_p = precedence inner_f
    let str = ppFormulaHelper inner_f
    if inner_p < outer_p then "(" + str + ")" 
    elif not (same_connective outer_f inner_f) && inner_p = outer_p && not (associativity outer_f = NonAssociative) then "(" + str + ")"
    elif same_connective outer_f inner_f && associativity inner_f = RightAssociative && pos = Left then "(" + str + ")"
    elif same_connective outer_f inner_f && associativity inner_f = LeftAssociative && pos = Right then "(" + str + ")"
    else str
  
  ppFormulaHelper f

let ppSequent (antecedents : Map<AssumpName, Formula>) (succedent : Formula) =
  let antecedents_str =
    let antecedents_formulas = Map.toList antecedents |> List.map snd |> List.map ppFormula
    if antecedents_formulas.Length > 0 then sprintf "%s " (String.concat ", " antecedents_formulas)
    else ""
  sprintf "%s⊢ %s" antecedents_str (ppFormula succedent)

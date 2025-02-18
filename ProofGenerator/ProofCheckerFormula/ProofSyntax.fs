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
  | Top | Bot | Pred _ -> 6
  | Eq _ -> 5
  | Neg _ -> 4
  | Con _ -> 3
  | Dis _ -> 2
  | Imp _ -> 1
  | All _ | Exi _ -> 0

type associativity = NonAssociative | LeftAssociative | RightAssociative

let associativity = function
  | Top | Bot | Pred _ -> NonAssociative
  | Neg _ -> NonAssociative 
  | Eq _ -> RightAssociative
  | Con _ -> LeftAssociative
  | Dis _ -> LeftAssociative
  | Imp _ -> RightAssociative
  | All _ | Exi _ -> RightAssociative 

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
    | Neg (Eq  (t1, t2)) -> sprintf "%s ≠ %s" (ppTerm t1) (ppTerm t2)
    | Neg f' -> sprintf "¬%s" (ppF f' Right)
    | Con (f1, f2) -> sprintf "%s ∧ %s" (ppF f1 Left) (ppF f2 Right) //⋀ ∧
    | Dis (f1, f2) -> sprintf "%s ∨ %s" (ppF f1 Left) (ppF f2 Right) //⋁ ∨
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
      | _ -> 
        if inner_p < outer_p then "(" + str + ")" 
        elif inner_p = outer_p && associativity inner_f = RightAssociative && pos = Left then "(" + str + ")"
        elif inner_p = outer_p && associativity inner_f = LeftAssociative && pos = Right then "(" + str + ")"
        else str
  
  ppFormulaHelper f 0


(*
How would a Lemma proof rule work?

  G |- A   G,A |- B
  -----------------
       G |- B

In the proof where it is used it should simply be referenced and whatever sequent it claims should be believed? should be believed

Though the lemma should also have an associated proof, which should be checked separately?
- What format should that proof have?
- Let's take the following example:
                        G |- Phi -> Psi   Phi -> Psi |- ~(Phi) \/ Psi
Lemma = imp_to_neg_dis  ------------------------------------
                                    G |- ~(Phi) \/ Psi
  How do we make sure that a certain lemma fits? And how should the proof be parametrized?
  Maybe there should be a separate formula variable thingy like \phi, which could stand for any formula?
  such that the structure could still be pattern matched?
  I.e. so we are aple to assign a formula to A and B
- But we also want to be able to reconstruct lemma/cut free proofs where we paste the proof of A
  into each use of the assumption of A in the proof of B
- Aha I think this is where the parameter and variable distinction possibly fits in?

| NamedFormual of Name

~(P -> Q) |- ~(~(A) \/ B)

Lemma ("imp_to_neg_dis", Assumption "Premise")


*)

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
//| Lemma of Proof * LemmaName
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

let rec getAssumptions proof =
  match proof with
  | Assumption assump ->
    Set.singleton assump
  | DisE (p1, (assump1, p2), (assump2, p3)) ->
    Set.unionMany ((Set.ofList [assump1 ; assump2])::(List.map getAssumptions [p1 ; p2 ; p3]))
  | ExiE (assump, p1, (_, p2)) ->
    Set.add assump (Set.union (getAssumptions p1) (getAssumptions p2))
  | ImpI ((assump, _), p)
  | NegI ((assump, _), p)
  | PBC ((assump, _), p) -> Set.add assump (getAssumptions p)
  | ConE1 p
  | ConE2 p
  | DisI1 (p, _)
  | DisI2 (_, p) 
  | BotE  (p, _)
  | ExiI (_, p, _, _)
  | AllE  (p, _)
  | AllI ((_, p), _) -> getAssumptions p
  | ConI (p1, p2)
  | ImpE (p1, p2)
  | NegE (p1, p2) 
  | EqE (_, p1, p2) -> Set.union (getAssumptions p1) (getAssumptions p2)
  | EqI _ -> Set.empty

let pickFreeAssumptionName (antecedents : Proof list) name =
  let names = List.map getAssumptions antecedents |> Set.unionMany
  let rec primeUntilFree name =
    if Set.contains name names then
      primeUntilFree (name+"'")
    else name
  primeUntilFree name


// Macros for other rules:
let MT (imp_LHS : Formula) (imp_proof : Proof) (neg_RHS_proof : Proof) : Proof =
  let MT_imp_LHS = pickFreeAssumptionName [imp_proof ; neg_RHS_proof] "MT_imp_LHS"
  NegI ((MT_imp_LHS, imp_LHS), NegE (ImpE (imp_proof, Assumption MT_imp_LHS), neg_RHS_proof))
   
let DblNegE (phi : Formula) (neg_neg_proof : Proof) =
  let DblNegE_assump = pickFreeAssumptionName [neg_neg_proof] "DblNegE_assump"
  PBC ((DblNegE_assump, Neg (phi)), NegE (Assumption DblNegE_assump, neg_neg_proof))

let LEM (phi : Formula) =
  let l3 = DisI1 (Assumption "LEM_phi_assump", Neg phi)
  let l4 = NegE (l3, Assumption "LEM_neg_LEM_assump")
  let l5 = NegI (("LEM_phi_assump", phi), l4)
  let l6 = DisI2 (phi, l5)
  let l7 = NegE (l6, Assumption "LEM_neg_LEM_assump")
  let l8 = NegI (("LEM_neg_LEM_assump", Neg (Dis (phi, Neg phi))), l7)
  DblNegE (Dis (phi, (Neg phi))) l8


let DblNegI (phi : Formula) (proof : Proof) =
  let DblNegI_assump = pickFreeAssumptionName [proof] "DblNegI_assump"
  NegI ((DblNegI_assump, Neg (phi)), NegE (proof, Assumption DblNegI_assump))
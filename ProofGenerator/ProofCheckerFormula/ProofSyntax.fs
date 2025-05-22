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
  | All _ | Exi _ -> NonAssociative 

type Pos = | Left | Right

let rec ppTerm = function
  | Var vn -> vn
  | Fun (fn, []) -> fn
  | Fun (fn, terms) -> sprintf "%s(%s)" fn (String.concat "," (List.map ppTerm terms))

let ppFormula f =
  let rec ppFormulaHelper f right_most =
    let ppF = addNecessaryParen f
    match f with
    | Top -> "⊤"
    | Bot -> "⊥"
    | Neg (Eq  (t1, t2)) -> sprintf "%s ≠ %s" (ppTerm t1) (ppTerm t2)
    | Neg f' -> sprintf "¬%s" (ppF right_most f' Right)
    | Con (f1, f2) -> sprintf "%s ∧ %s" (ppF false f1 Left) (ppF right_most f2 Right) //⋀ ∧
    | Dis (f1, f2) -> sprintf "%s ∨ %s" (ppF false f1 Left) (ppF right_most f2 Right) //⋁ ∨
    | Imp (f1, f2) -> sprintf "%s → %s" (ppF false f1 Left) (ppF right_most f2 Right) 
    | Pred (pn, terms) ->
      if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
      else pn
    | All (x, f) -> sprintf "∀%s. %s" x (ppF right_most f Right)
    | Exi (x, f) -> sprintf "∃%s. %s" x (ppF right_most f Right)
    | Eq  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)

  and addNecessaryParen outer_f right_most inner_f pos = 
    let outer_p = precedence outer_f
    let inner_p = precedence inner_f
    let str = ppFormulaHelper inner_f right_most
    match inner_f with
      | All _ | Exi _ when right_most -> str
      | _ -> 
        if inner_p < outer_p then "(" + str + ")" 
        elif inner_p = outer_p && associativity inner_f = RightAssociative && pos = Left then "(" + str + ")"
        elif inner_p = outer_p && associativity inner_f = LeftAssociative && pos = Right then "(" + str + ")"
        else str
  
  ppFormulaHelper f true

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
  | ExiE  of AssumpName * Proof * (VarName * Proof)                // PAssumpName ; Gamma |- Exi x. P ; (x' ; Gamma,P[x'/x] |- Q)  ==>  Q
  | ExiI  of Formula * Proof * Term * VarName         // P ; Gamma |- P[x'/x] ; x' ; x                  ==>  Exi x.P
  | AllE  of Proof * Term                             // Gamma |- All x. P ; t                          ==>  P[t/x]
  | AllI  of (VarName * Proof) * VarName              // (x' ; Gamma |- P[x'/x]) ; x                    ==>  All x. P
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
type ProofSchema = Map<Name, PredOrFun * arity> * Map<AssumpName, Formula> * Formula * Proof
// Sequent, natural deduction proof (some tree structure of proof rules, with top level giving antecedent)
let extractPredFunArities formula =
  let rec extractFromTerm (m : Map<Name, PredOrFun * arity>) (term : Term) =
    match term with
    | Var _ -> m
    | Fun (fn, terms) ->
      match Map.tryFind fn m with
      | Some (FunType, n) when n = terms.Length ->
        List.fold extractFromTerm m terms
      | Some (FunType, n) -> failwithf "Function symbol %s was already recorded as having arity %i but is also used with arity %i" fn n terms.Length
      | Some (PredType, _) -> failwithf "Function symbol %s was already recorded as a predicate" fn
      | None ->
        List.fold extractFromTerm (Map.add fn (FunType, terms.Length) m) terms
  let rec extractFromFormula m formula =
    match formula with
    | Top | Bot -> m
    | Neg f
    | All (_, f)
    | Exi (_, f) ->
      extractFromFormula m f
    | Con (f1, f2)
    | Dis (f1, f2)
    | Imp (f1, f2) ->
      let m1 = extractFromFormula m f1
      extractFromFormula m1 f2
    | Pred (pn, terms) ->
      match Map.tryFind pn m with
      | Some (PredType, n) when n = terms.Length ->
        List.fold extractFromTerm m terms
      | Some (PredType, n) -> failwithf "Predicate symbol %s was already recorded as having arity %i but is also used with arity %i" pn n terms.Length
      | Some (FunType, _) -> failwithf "Predicate symbol %s was already recorded as a function symbol" pn
      | None ->
        List.fold extractFromTerm (Map.add pn (PredType, terms.Length) m) terms
    | Eq (t1, t2) ->
      let m1 = extractFromTerm m t1
      extractFromTerm m1 t2
  extractFromFormula Map.empty formula

let rec replaceNegationWithImplicationBot f =
  let rni = replaceNegationWithImplicationBot
  match f with
  | Top -> Imp (Bot, Bot) // JUST TESTING SOMETHING!!
  | Bot | Pred _ | Eq  _ -> f
  | Neg f' -> Imp(rni f', Bot)
  | Con (f1, f2) -> Con (rni f1, rni f2)
  | Dis (f1, f2) -> Dis (rni f1, rni f2)
  | Imp (f1, f2) -> Imp (rni f1, rni f2)
  | All (v, f) -> All (v, rni f)
  | Exi (v, f) -> Exi (v, rni f)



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
  | ExiE (assump, p1, (_, p2)) 
  | Cut (p1, (assump, _, p2)) ->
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
  | TopI -> Set.empty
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

let DeMorgansLawNegDisForward (phi : Formula) (psi : Formula) (proof : Proof) =
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let box2_assump = pickFreeAssumptionName [proof] "box2"
  let l1 = proof
  let l2 = Assumption box1_assump
  let l3 = DisI1 (l2,  psi)
  let box1 = NegE (l3, l1)
  let l4 = NegI ((box1_assump, phi), box1)
  let l5 = Assumption box2_assump
  let l6 = DisI2 (phi, l5)
  let box2 = NegE (l6, l1)
  let l7 = NegI ((box2_assump, psi), box2)
  ConI (l4, l7)

let DeMorgansLawNegDisBackward (phi : Formula) (psi : Formula) (proof : Proof) =
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let box2_assump = pickFreeAssumptionName [proof] "box2"
  let box3_assump = pickFreeAssumptionName [proof] "box3"
  let l1 = proof
  let l2 = Assumption box3_assump
  let l3 = Assumption box1_assump
  let l4 = ConE1 l1
  let box1 = NegE (l3, l4)
  let l5 = Assumption box2_assump
  let l6 = ConE2 l1
  let box2 = NegE (l5, l6)
  let box3 = DisE (l2, (box1_assump, box1), (box2_assump, box2))
  NegI ((box3_assump, Dis (phi, psi)), box3)

let DeMorgansLawNegConForward (phi : Formula) (psi : Formula) (proof : Proof) =
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let box2_assump = pickFreeAssumptionName [proof] "box2"
  let box3_assump = pickFreeAssumptionName [proof] "box3"
  let l1 = proof
  let l2 = LEM (phi)
  let l3 = Assumption box2_assump
  let l4 = Assumption box1_assump
  let l5 = ConI (l3, l4)
  let box1 = NegE (l5, l1)
  let l6 = NegI ((box1_assump, psi), box1)
  let box2 = DisI2 (Neg phi, l6)
  let l7 = Assumption box3_assump
  let box3 = DisI1 (l7, Neg psi)
  DisE (l2, (box2_assump, box2), (box3_assump, box3))

let DeMorgansLawNegConBackward (phi : Formula) (psi : Formula) (proof : Proof) =
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let box2_assump = pickFreeAssumptionName [proof] "box2"
  let box3_assump = pickFreeAssumptionName [proof] "box3"
  let l1 = proof
  let l2 = Assumption box3_assump
  let l3 = Assumption box1_assump
  let l4 = ConE1 l2
  let box1 = NegE (l4, l3)
  let l6 = Assumption box2_assump
  let l7 = ConE2 l2
  let box2 = NegE (l7, l6)
  let box3 = DisE (l1, (box1_assump, box1), (box2_assump, box2))
  NegI ((box3_assump, Con(phi, psi)), box3)

let impBotToNeg phi phi_imp_bot_proof = // returns neg_phi
  let imp_bot_to_neg_assump = pickFreeAssumptionName [phi_imp_bot_proof] "imp_bot_to_neg_assump"
  NegI ((imp_bot_to_neg_assump, phi), ImpE (phi_imp_bot_proof, Assumption imp_bot_to_neg_assump))

let negToImpBot phi neg_phi_proof =
  let phi_assump = pickFreeAssumptionName [neg_phi_proof] "phi_assump"
  ImpI ((phi_assump, phi), NegE (Assumption phi_assump, neg_phi_proof))

let existNegation (psi : Formula) (var_name: VarName) (proof : Proof) =
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let l1 = proof
  let l2 = Assumption box1_assump
  let l3 = ExiI (psi, l2, Var var_name, var_name)
  let l4 = NegE (l3, l1)
  let l5 = NegI ((box1_assump, psi), l4)
  let l6 = ExiI (Neg psi, l5, Var var_name, var_name)
  l6

let allNegation (psi : Formula) (var_name: VarName) (proof : Proof) =
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let l1 = proof
  let l2 = Assumption box1_assump
  let l3 = l2
  let l4 = AllI ((var_name, l3), var_name)
  let l5 = NegE (l4, l1)
  let l6 = NegI ((box1_assump, psi), l5)
  let l7 = AllI ((var_name, l6), var_name)
  l7

let allConLeft (var_name: VarName) (proof : Proof) = 
  let l1 = proof
  let l2 = ConE1 l1
  let l3 = ConE2 l1
  let l4 = AllE (l2, Var var_name)
  let l5 = ConI (l4, l3)
  let l6 = AllI ((var_name, l5), var_name)
  l6

let allConRight (var_name: VarName) (proof : Proof) = 
  let l1 = proof
  let l2 = ConE1 l1
  let l3 = ConE2 l1
  let l4 = AllE (l3, Var var_name)
  let l5 = ConI (l2, l4)
  let l6 = AllI ((var_name, l5), var_name)
  l6

let allDisLeft (phi : Formula) (psi : Formula) (var_name: VarName) (proof : Proof) = 
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let box2_assump = pickFreeAssumptionName [proof] "box2"
  let l1 = proof
  let l2 = Assumption box1_assump
  let l3 = AllE (l2, Var var_name)
  let l4 = DisI1 (l3, psi)
  let l5 = AllI ((var_name, l4), var_name)
  let l6 = Assumption box2_assump
  let l7 = DisI2 (phi, l6)
  let l8 = AllI ((var_name, l7), var_name)
  let l9 = DisE (l1, (box1_assump, l5), (box2_assump, l8))
  l9

let allDisRight (phi : Formula) (psi : Formula) (var_name: VarName) (proof : Proof) = 
  let box1_assump = pickFreeAssumptionName [proof] "box1"
  let box2_assump = pickFreeAssumptionName [proof] "box2"
  let l1 = proof
  let l2 = Assumption box2_assump
  let l3 = DisI1 (l2, psi)
  let l4 = AllI ((var_name, l3), var_name)
  let l5 = Assumption box1_assump
  let l6 = AllE (l5, Var var_name)
  let l7 = DisI2 (phi, l6)
  let l8 = AllI ((var_name, l7), var_name)
  let l9 = DisE (l1, (box2_assump, l4), (box1_assump, l8))
  l9

let rec getProofDepth proof =
  match proof with 
  | TopI
  | EqI _
  | Assumption _ -> 1
  | DisI1 (p, _) 
  | DisI2 (_, p)
  | ImpI  (_, p) 
  | NegI  (_, p) 
  | BotE  (p, _)  
  | PBC   (_, p)
  | ExiI  (_, p, _, _) 
  | AllE  (p, _) 
  | AllI  ((_, p), _)
  | ConE1 p 
  | ConE2 p -> 1 + getProofDepth p
  | ConI  (p1, p2) 
  | ImpE  (p1, p2) 
  | NegE  (p1, p2) 
  | Cut   (p1, (_, _, p2)) 
  | ExiE  (_, p1, (_, p2)) 
  | EqE  (_, p1, p2) ->
    1 + max (getProofDepth p1)  (getProofDepth p2)
  | DisE  (p1, (_, p2), (_, p3)) ->
    1 + max (getProofDepth p1) (max (getProofDepth p2) (getProofDepth p3))
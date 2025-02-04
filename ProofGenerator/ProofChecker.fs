module ProofChecker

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
  | ExiE  of Proof * (VarName * Proof)
  | ExiI  of Proof * Term * VarName
  | AllE  of Proof * Term
  | AllI  of (VarName * Proof) * VarName // Unsure about whether we should group the first two
  | EqI   of Term
  | EqE   of Proof * Proof * Formula

//                  antecedents |- succedent by proof
type ProofSchema = Set<Formula> * Formula * Proof
  // Sequent, natural deduction proof (some tree structure of proof rules, with top level giving antecedent)

exception CheckingError of string * (Set<Formula>) * Proof * Formula

let check ((antecedents, succedent, proof) : ProofSchema) : unit = // Will just fail if it encounters a problem in the proof
  let rec checkProof active_assumptions proof : Formula =
    let cp = checkProof active_assumptions
    match proof with
    | Assumption assump ->
      if not (Set.contains assump active_assumptions) then raise (CheckingError ("Assumption not active", active_assumptions, proof, assump))
      else assump
    | ConE1 proof ->
      match cp proof with
      | Con (f1, _) -> f1
      | f -> raise (CheckingError ("Antecedent to ConE1 was not a conjuction", active_assumptions, proof, f))
    | ConE2 proof ->
      match cp proof with
      | Con (_, f2) -> f2
      | f -> raise (CheckingError ("Antecedent to ConE2 was not a conjuction", active_assumptions, proof, f))
    | ConI (proof1, proof2) -> Con (cp proof1, cp proof2)
    
    | DisE (dis_proof, proof1, proof2) ->
      match cp dis_proof with
      | Dis (f1, f2) ->
        let active_assumptions1 = Set.add f1 active_assumptions
        let active_assumptions2 = Set.add f2 active_assumptions
        let f_p1 = checkProof active_assumptions1 proof1
        let f_p2 = checkProof active_assumptions2 proof2
        if f_p1 <> f_p2 then raise (CheckingError (sprintf "The two proofs in DisE did not prove the same formula: %A != %A" f_p1 f_p2, active_assumptions, proof, f_p1))
        else f_p1
      | f -> raise (CheckingError ("Antecedent to DisE was not a disjuction", active_assumptions, dis_proof, f))
    
    | DisI1 (proof, f2) -> Dis (cp proof, f2)
    | DisI2 (f1, proof) -> Dis (f1, cp proof)
    
    | ImpE (proof1, proof2) ->
      match (cp proof1, cp proof2) with
      | (Imp (f1, f2), f3) -> 
        if f1 <> f3 then raise (CheckingError ("Antecedent to ImpE did not match LHS of implication", active_assumptions, proof, f3))
        else f2
      | (f, _) -> raise (CheckingError ("Antecedent to ImpE was not an implication", active_assumptions, proof1, f))

    | ImpI (assump, proof) ->
      let active_assumptions' = Set.add assump active_assumptions
      let rhs = checkProof active_assumptions' proof
      Imp (assump, rhs)
    
    | NegE (proof1, proof2) ->
      match (cp proof1, cp proof2) with
      | (f1, Neg f2) -> 
        if f1 <> f2 then raise (CheckingError ("Antecedents to NegE was not a negation of one another", active_assumptions, proof, f1))
        else Bot
      | (f, _) -> raise (CheckingError ("Antecedent to NegE was not a negation", active_assumptions, proof2, f))
    | NegI (assump, proof) ->
      match (assump, cp proof) with
      | (f1, f2) -> 
        if Bot <> f2 then raise (CheckingError ("The proof in NegI did not prove Bot", active_assumptions, proof, f2))
        else Neg f1
    | BotE  (bot_proof, f) ->
      match cp bot_proof with
      | Bot -> f
      | not_bot_f -> raise (CheckingError ("Antecedent to BotE was not bottom", active_assumptions, bot_proof, not_bot_f))
    
  | DblNegE of Proof
  // Intuitionistic First-Order Rules
  | ExiE  of Proof * (VarName * Proof)
  | ExiI  of Proof * Term * VarName
  | AllE  of Proof * Term
  | AllI  of (VarName * Proof) * VarName // Unsure about whether we should group the first two
  | EqI   of Term
  | EqE   of Proof * Proof * Formula

    | p -> failwithf "Rest of proof rules are not implemented yet."
  
  let final_formula = checkProof antecedents proof
  if final_formula = succedent then ()
  else failwithf "ERROR: The proof for the sequent %A |- %A proves: %A" antecedents succedent final_formula


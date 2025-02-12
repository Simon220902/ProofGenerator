module NewProofChecker

open ProofSyntax

let checkProof ((antecedents, succedent, proof) : ProofSchema) =
  let initially_active_variables = 
  let rec checkSubProof active_varibales ((antecedents, succedent, proof) : ProofSchema) =
    match proof with
    | Assumption of AssumpIndex
    | ConE1 of Proof
    | ConE2 of Proof
    | ConI  of Proof * Proof
    | DisE  of Proof * Proof * Proof
    | DisI1 of Proof
    | DisI2 of Proof 
    | ImpE  of Proof * Proof
    | ImpI  of AssumpIndex * Proof
    | NegE  of Proof * Proof
    | NegI  of AssumpIndex * Proof
    | BotE  of Proof * Formula
    // Classic Propositional Rules
    | PBC of AssumpIndex * Proof
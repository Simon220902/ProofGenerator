module WriteNormalizedCNFBoxProof

open ProofSyntax
open BoxProofSyntax
open BoxProverPrinter
open ProofNormalization
open CNF
open System.IO


let writeNormalizedCNFBoxProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let filePath = "generated/cnf_proofs.elf"
    File.WriteAllText(filePath, "")
    let testCNFNormalize formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        let normalized_proof1 = normalizeProof proofschema1
        let normalized_proof2 = normalizeProof proofschema2
        File.AppendAllText(filePath, (ppBoxProver (test_name+"1") normalized_proof1))
        File.AppendAllText(filePath, (ppBoxProver (test_name+"2") normalized_proof2))
    
    let cnf1 =
        //~(P => (~(Q /\ (~P => Q))))
        let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        testCNFNormalize formula true "CNF1"
    ()
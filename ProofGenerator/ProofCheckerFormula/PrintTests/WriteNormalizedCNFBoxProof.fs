module WriteNormalizedCNFBoxProof

open ProofSyntax
open BoxProofSyntax
open ProofNormalization
open CNF
open System.IO


let writeNormalizedCNFBoxProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let filePath = "cnf_proofs.elf"
    File.WriteAllText(filePath, "")
    let testCNFNormalize formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        let (pred_fun_arities1, antecedents1, succedent1, proof1) = proofschema1
        let normalized_proof1 = normalizeProof (pred_fun_arities1, antecedents1, succedent1, proof1)
        let (pred_fun_arities2, antecedents2, succedent2, proof2) = proofschema2
        let normalized_proof2 = normalizeProof (pred_fun_arities2, antecedents2, succedent2, proof2)
        File.AppendAllText(filePath, (ppBoxProver (test_name+"1") (pred_fun_arities1, antecedents1, succedent1, normalized_proof1)))
        File.AppendAllText(filePath, (ppBoxProver (test_name+"2") (pred_fun_arities2, antecedents2, succedent2, normalized_proof2)))
    
    let cnf1 =
        //~(P => (~(Q /\ (~P => Q))))
        let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        testCNFNormalize formula true "CNF1"
    ()
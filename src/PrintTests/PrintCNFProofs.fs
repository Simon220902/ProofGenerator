module PrintCNFProofs

open ProofSyntax
open ProofCheckHelper
open CNF
open ProofNormalization
open InversionDerivation

let printCNFProofs () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    let testCNF formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        printfn "\n**************************** %s TEST ****************************" test_name
        printfn "CNF(NNF(IMPL_FREE(%s))) ≡ %s" (ppFormula formula) (ppFormula cnf_formula)
        printfn "=========================== PROOF TO CNF ==========================="
        checkProof_helper print_on_success "Proof to CNF" proofschema1 true
        printfn "=========================== PROOF FROM CNF ==========================="
        checkProof_helper print_on_success "Proof from CNF" proofschema2 true

    let cnf1 =
        //~(P => (~(Q /\ (~P => Q))))
        let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        testCNF formula true "CNF1"
    
    let cnf2 =
        //(p ∧ (¬q → ¬p)) → q (From LICS 2018 exam Question 4.4(b))
        let formula = Imp (Con (P, Imp (Neg Q, Neg P)), Q)
        testCNF formula false "CNF2"
    ()

let printNormalizedCNFProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    let testCNFNormalize formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        let normalized_proof1 = normalizeProof proofschema1
        let normalized_proof2 = normalizeProof proofschema2
        printfn "\n**************************** %s TEST ****************************" test_name
        printfn "CNF(NNF(IMPL_FREE(%s))) ≡ %s" (ppFormula formula) (ppFormula cnf_formula)
        printfn "=========================== PROOF TO CNF ==========================="
        checkProof_helper print_on_success "Proof to CNF" normalized_proof1 true
        printfn "=========================== PROOF FROM CNF ==========================="
        checkProof_helper print_on_success "Proof from CNF" normalized_proof2 true
    
    let cnf1 =
        //~(P => (~(Q /\ (~P => Q))))
        let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        testCNFNormalize formula true "CNF1"
    ()


let printCNFProofsAndGeneratedProofs () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    let testCNF formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        printfn "\n**************************** %s TEST ****************************" test_name
        printfn "CNF(NNF(IMPL_FREE(%s))) ≡ %s" (ppFormula formula) (ppFormula cnf_formula)
        printfn "=========================== CNF PROVER PROOF TO CNF ==========================="
        checkProof_helper print_on_success "CNF PROOF: Proof to CNF" proofschema1 true
        let cnf_normalized_proof = normalizeProof proofschema1
        checkProof_helper print_on_success "CNF PROOF NORMALIZED: Proof to CNF" cnf_normalized_proof true
        printfn "=========================== Proof Generator PROOF TO CNF ==========================="

        let antecedents = Map.ofList [("Prem", formula)]
        let proof_refs = Map.ofList [(formula, Assumption "Prem")]
        let succedent = cnf_formula
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let parameters = Map.empty
        let proof = iterativeDeepeningWithProofClassical 10000 proof_refs succedent |> Option.get
        checkProof_helper print_on_success "GENERATED PROOF: Proof to CNF" (pred_fun_arities, parameters, antecedents, succedent, proof) true
        let normalized_proof = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        checkProof_helper print_on_success "GENERATED PROOF NORMALIZED: Proof to CNF" normalized_proof true


    // let cnf1 =
    //     //~(P => (~(Q /\ (~P => Q))))
    //     let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
    //     testCNF formula true "CNF1"
    
    let cnf2 =
        //(p ∧ (¬q → ¬p)) → q (From LICS 2018 exam Question 4.4(b))
        let formula = Imp (Con (P, Imp (Neg Q, Neg P)), Q)
        testCNF formula true "CNF2"
    ()
module PrintCNFProofs

open ProofSyntax
open ProofCheckHelper
open CNF
open ProofNormalization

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
        let (pred_fun_arities1, antecedents1, succedent1, proof1) = proofschema1
        let normalized_proof1 = normalizeProof (pred_fun_arities1, antecedents1, succedent1, proof1)
        let (pred_fun_arities2, antecedents2, succedent2, proof2) = proofschema2
        let normalized_proof2 = normalizeProof (pred_fun_arities2, antecedents2, succedent2, proof2)
        printfn "\n**************************** %s TEST ****************************" test_name
        printfn "CNF(NNF(IMPL_FREE(%s))) ≡ %s" (ppFormula formula) (ppFormula cnf_formula)
        printfn "=========================== PROOF TO CNF ==========================="
        checkProof_helper print_on_success "Proof to CNF" (pred_fun_arities1, antecedents1, succedent1, normalized_proof1) true
        printfn "=========================== PROOF FROM CNF ==========================="
        checkProof_helper print_on_success "Proof from CNF" (pred_fun_arities2, antecedents2, succedent2, normalized_proof2) true
    
    let cnf1 =
        //~(P => (~(Q /\ (~P => Q))))
        let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        testCNFNormalize formula true "CNF1"
    ()

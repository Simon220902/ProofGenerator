open ProofSyntax
open OccursFreeIn
open Substitute
open ProofChecker
open BoxProofSyntax
open CNF
open FormulaGenerator
open TruthTable
open ProofNormalization
open FocusedDerivations

open System.IO

open ConsoleTables
let checkProof_helper print_on_success proof_name (pred_fun_arities, antecedents, succedent, proof) classical =
    let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
    let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
    try
        check classical (pred_fun_arities, antecedents, succedent, proof)
        printfn "\u001b[32m✓\u001b[0m %s" proof_and_sequent
        if print_on_success then printfn "%s" (ppBoxProof box_proof)
    with
        | CheckingError(error_msg, active_assumptions, proof, formula_opt) ->
            printfn "\u001b[31mERROR\u001b[0m - %s" proof_and_sequent
            printfn "\t%s"error_msg
            printfn "\t\tActive assumptions: %s" (String.concat "," (Map.toList active_assumptions |> List.map snd |> List.map ppFormula))
            if Option.isSome formula_opt then printfn "\t\tFormula: %s" (ppFormula (Option.get formula_opt))
            printfn "\t\tProof:\n%s" (ppBoxProof box_proof)
        | ProofError (error_msg, final_formula) ->
            printfn "%s %s" error_msg (ppFormula final_formula)
            printfn "\t\tProof:\n%s" (ppBoxProof box_proof)
        | ex -> printfn "Unknown error: %s" ex.Message

let checkProof = checkProof_helper true

let printProofsAndCheck () = 
    printfn "\n============ TESTING OF proof checker ============"
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])

    printfn "\nProofs from LICS Assignments:"
    // LICS Assignment 1 
    //          (1.2.1(b))
    let check_1_2_1_b =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        let proof = ConI (ConE2 (Assumption "Prem"), ConE1 ( Assumption "Prem"))
        checkProof "Proof Exercise 1.2.1(b)" (pred_fun_arities, antecedents, succedent, proof) false
    //          (1.2.1(f))
    let check_1_2_1_f =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        let proof = ImpI (("imp_assump", Con (P, Q)), ConE1 (Assumption "imp_assump"))
        checkProof "Proof Exercise 1.2.1(f)" (pred_fun_arities, antecedents, succedent, proof) false

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    let check_1_2_1_y =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0));("R", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Dis (Con (P, Q), Con (P, R)))]
        let succedent = Con (P, Dis (Q, R))
        let proof =
            let prem = Assumption "Prem"
            let box_ass_p_q = ConI (
                ConE1 (Assumption "Con_p_q"),
                DisI1 (ConE2 (Assumption "Con_p_q"), R))
            let box_ass_p_r = ConI (
                ConE1 (Assumption "Con_p_r"),
                DisI2 (Q, ConE2 (Assumption "Con_p_r")))
            DisE (prem, ("Con_p_q",  box_ass_p_q), ("Con_p_r", box_ass_p_r))
        checkProof "Proof Exercise 1.2.1(y)" (pred_fun_arities, antecedents, succedent, proof) false

    //Exercise 1.2.3(n)
    let check_1_2_3_n =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))

        let proof =
            let bot3 =
                let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
                let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
                DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * Proof
            NegI (("Dis", Dis (Neg P, Neg Q)), bot3)
        checkProof "Proof Exercise 1.2.3(n)" (pred_fun_arities, antecedents, succedent, proof) false


    //Exercise 1.2.3(q)
    let check_1_2_3_q =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)); ("Q", (PredType, 0)); ("R", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Dis (Imp (P, Q), Imp (Q, R))

        let proof =
            let l1 = LEM Q
            let l4 = Assumption "Q"
            let l5 = ImpI (("P", P), Assumption "Q")
            let l6 = DisI1 (l5, Imp (Q, R))

            let l9 = NegE (Assumption "Q", Assumption "neg_Q")
            let l10 = BotE (l9, R)
            let l11 = ImpI (("Q", Q), l10)
            let l12 = DisI2 (Imp (P, Q), l11)
            DisE (l1, ("Q", l6), ("neg_Q", l12))
        checkProof "Proof Exercise 1.2.3(q)" (pred_fun_arities, antecedents, succedent, proof) true

    // //Exercise 2.3.1(a)
    let check_2_3_1_a =
        let pred_fun_arities = Map.ofList [("0", (FunType, 0))]
        let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
        let antecedents = Map.ofList [("Prem", assumption_f)]
        let succedent = Eq (Fun ("0", []), Var "x")
        let proof =
            EqE ((Eq (Var "y'", Var "x"), "y'"), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
        checkProof "Proof Exercise 2.3.1(a)" (pred_fun_arities, antecedents, succedent, proof) false

    //Exercise 2.3.7(c)
    let check_2_3_7_c =
        let pred_fun_arities = Map.ofList [("P", (PredType, 2))]
        let antecedents = Map.ofList [("Premise", Exi ("x", All ("y", Pred ("P", [Var "x" ; Var "y"]))))]
        let succedent = All ("y", Exi ("x", Pred ("P", [Var "x" ; Var "y"])))
        let proof =
            let l1 = Assumption "Premise"
            let l3 = Assumption "Assump_ExiE"
            let l5 = AllE (l3, Var "y'")
            let l6 = ExiI (Pred ("P", [Var "x" ; Var "y'"]), l5, Var "x'", "x")
            let l7 = AllI (("y'", l6), "y")
            ExiE ("Assump_ExiE", l1, ("x'", l7))
        checkProof "Proof Exercise 2.3.7(c)" (pred_fun_arities, antecedents, succedent, proof) false

    //Exercise 2.3.9(a)
    let check_2_3_9_a =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("Q", (PredType, 1))]
        let antecedents = Map.ofList [("Premise", Exi ("x", Imp (S, Q_pred "x")))]
        let succedent = Imp (S, Exi ("x", Q_pred "x"))
        let proof =
            let l1 = Assumption "Premise"
            let l2 = Assumption "Assump_ExiI"
            let l3 = Assumption "Assump_S"
            let b1 = ExiI (Q_pred "x", ImpE (l2, l3), Var "x'", "x")
            let b2 = ImpI (("Assump_S", S), b1)
            ExiE ("Assump_ExiI", l1, ("x'", b2))
        checkProof "Proof Exercise 2.3.9(a)" (pred_fun_arities, antecedents, succedent, proof) false

    printfn "\nProofs from LICS Exam:"
    // LICS Exam question that uses MT and Double negation
    let check_Exam_question_MT_Double_negation_elim =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Con (Imp (S, R), Imp (Neg T, Neg R)))]
        let succedent = Imp (S, T)
        let proof =
            let l1 = Assumption "Premise"
            let l2 = Assumption "Assump_S"
            let l3 = ConE1 l1
            let l4 = ImpE (l3, l2)
            let l5 = ConE2 l1
            let l6 = DblNegI R l4
            let l7 = MT (Neg T) l5 l6
            let l8 = DblNegE T l7
            ImpI (("Assump_S", S), l8)
        checkProof "LICS Exam Question 1.1(a)" (pred_fun_arities, antecedents, succedent, proof) true
    // Checking get_assumptions and pick new name
    let nested_macro_use =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
        let succedent = Neg S
        let proof =
            let l1 = Assumption "Premise"
            let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
            let l3 = DblNegE (Imp (S, R)) l2
            MT S l3 (Assumption "Neg_R")
        checkProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, antecedents, succedent, proof) true
    ()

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

let printTruthTables () =
    List.init 100 (fun _ -> generatorMediumFormula())
    |> List.iter (fun f -> 
        let truth_table = getTruthTable f
        if validTruthTable truth_table then
            ppTruthTable truth_table |> printfn "%s")

// printCNFProofs ()
// printProofsAndCheck ()
// printTruthTables()
// printCNFProofs ()
// printProofsAndCheck ()

// printfn "%s" (ppFormula (generatorMediumFormula ()))

// printfn "%s" (ppFormula (generatorMediumFormula ()))

// printfn "%s" (ppFormula (generatorMediumFormula ()))

let printBoxProverProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])

    let filePath = "box_prover_proofs.elf"

    let check_1_2_1_y =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0));("R", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Dis (Con (P, Q), Con (P, R)))]
        let succedent = Con (P, Dis (Q, R))
        let proof =
            let prem = Assumption "Prem"
            let box_ass_p_q = ConI (
                ConE1 (Assumption "Con_p_q"),
                DisI1 (ConE2 (Assumption "Con_p_q"), R))
            let box_ass_p_r = ConI (
                ConE1 (Assumption "Con_p_r"),
                DisI2 (Q, ConE2 (Assumption "Con_p_r")))
            DisE (prem, ("Con_p_q",  box_ass_p_q), ("Con_p_r", box_ass_p_r))
        // checkProof "Proof Exercise 1.2.1(y)" (pred_fun_arities, antecedents, succedent, proof) false
        File.WriteAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_y" (pred_fun_arities, antecedents, succedent, proof)))
    
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    // LICS Assignment 1 
    //          (1.2.1(b))
    let check_1_2_1_b =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        let proof = ConI (ConE2 (Assumption "Prem"), ConE1 ( Assumption "Prem"))
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_b" (pred_fun_arities, antecedents, succedent, proof)))
        // checkProof "Proof Exercise 1.2.1(b)" (pred_fun_arities, antecedents, succedent, proof) false
    //          (1.2.1(f))
    let check_1_2_1_f =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        let proof = ImpI (("imp_assump", Con (P, Q)), ConE1 (Assumption "imp_assump"))
        // checkProof "Proof Exercise 1.2.1(f)" (pred_fun_arities, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_f" (pred_fun_arities, antecedents, succedent, proof)))

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    let check_1_2_1_y =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0));("R", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Dis (Con (P, Q), Con (P, R)))]
        let succedent = Con (P, Dis (Q, R))
        let proof =
            let prem = Assumption "Prem"
            let box_ass_p_q = ConI (
                ConE1 (Assumption "Con_p_q"),
                DisI1 (ConE2 (Assumption "Con_p_q"), R))
            let box_ass_p_r = ConI (
                ConE1 (Assumption "Con_p_r"),
                DisI2 (Q, ConE2 (Assumption "Con_p_r")))
            DisE (prem, ("Con_p_q",  box_ass_p_q), ("Con_p_r", box_ass_p_r))
        // checkProof "Proof Exercise 1.2.1(y)" (pred_fun_arities, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_y" (pred_fun_arities, antecedents, succedent, proof)))

    //Exercise 1.2.3(n)
    let check_1_2_3_n =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))

        let proof =
            let bot3 =
                let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
                let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
                DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * Proof
            NegI (("Dis", Dis (Neg P, Neg Q)), bot3)
        // checkProof "Proof Exercise 1.2.3(n)" (pred_fun_arities, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_3_n" (pred_fun_arities, antecedents, succedent, proof)))


    //Exercise 1.2.3(q)
    let check_1_2_3_q =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)); ("Q", (PredType, 0)); ("R", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Dis (Imp (P, Q), Imp (Q, R))

        let proof =
            let l1 = LEM Q
            let l4 = Assumption "Q"
            let l5 = ImpI (("P", P), Assumption "Q")
            let l6 = DisI1 (l5, Imp (Q, R))

            let l9 = NegE (Assumption "Q", Assumption "neg_Q")
            let l10 = BotE (l9, R)
            let l11 = ImpI (("Q", Q), l10)
            let l12 = DisI2 (Imp (P, Q), l11)
            DisE (l1, ("Q", l6), ("neg_Q", l12))
        // checkProof "Proof Exercise 1.2.3(q)" (pred_fun_arities, antecedents, succedent, proof) true
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_3_q" (pred_fun_arities, antecedents, succedent, proof)))

    // //Exercise 2.3.1(a)
    let check_2_3_1_a =
        let pred_fun_arities = Map.ofList [("0", (FunType, 0))]
        let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
        let antecedents = Map.ofList [("Prem", assumption_f)]
        let succedent = Eq (Fun ("0", []), Var "x")
        let proof =
            EqE ((Eq (Var "y'", Var "x"), "y'"), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
        // checkProof "Proof Exercise 2.3.1(a)" (pred_fun_arities, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_2_3_1_a" (pred_fun_arities, antecedents, succedent, proof)))

    //Exercise 2.3.7(c)
    let check_2_3_7_c =
        let pred_fun_arities = Map.ofList [("P", (PredType, 2))]
        let antecedents = Map.ofList [("Premise", Exi ("x", All ("y", Pred ("P", [Var "x" ; Var "y"]))))]
        let succedent = All ("y", Exi ("x", Pred ("P", [Var "x" ; Var "y"])))
        let proof =
            let l1 = Assumption "Premise"
            let l3 = Assumption "Assump_ExiE"
            let l5 = AllE (l3, Var "y'")
            let l6 = ExiI (Pred ("P", [Var "x" ; Var "y'"]), l5, Var "x'", "x")
            let l7 = AllI (("y'", l6), "y")
            ExiE ("Assump_ExiE", l1, ("x'", l7))
        // checkProof "Proof Exercise 2.3.7(c)" (pred_fun_arities, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_2_3_7_c" (pred_fun_arities, antecedents, succedent, proof)))

    //Exercise 2.3.9(a)
    let check_2_3_9_a =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("Q", (PredType, 1))]
        let antecedents = Map.ofList [("Premise", Exi ("x", Imp (S, Q_pred "x")))]
        let succedent = Imp (S, Exi ("x", Q_pred "x"))
        let proof =
            let l1 = Assumption "Premise"
            let l2 = Assumption "Assump_ExiI"
            let l3 = Assumption "Assump_S"
            let b1 = ExiI (Q_pred "x", ImpE (l2, l3), Var "x'", "x")
            let b2 = ImpI (("Assump_S", S), b1)
            ExiE ("Assump_ExiI", l1, ("x'", b2))
        // checkProof "Proof Exercise 2.3.9(a)" (pred_fun_arities, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_2_3_9_a" (pred_fun_arities, antecedents, succedent, proof)))

    // LICS Exam question that uses MT and Double negation
    let check_Exam_question_MT_Double_negation_elim =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Con (Imp (S, R), Imp (Neg T, Neg R)))]
        let succedent = Imp (S, T)
        let proof =
            let l1 = Assumption "Premise"
            let l2 = Assumption "Assump_S"
            let l3 = ConE1 l1
            let l4 = ImpE (l3, l2)
            let l5 = ConE2 l1
            let l6 = DblNegI R l4
            let l7 = MT (Neg T) l5 l6
            let l8 = DblNegE T l7
            ImpI (("Assump_S", S), l8)
        // checkProof "LICS Exam Question 1.1(a)" (pred_fun_arities, antecedents, succedent, proof) true
        File.AppendAllText(filePath, (ppBoxProver "LICS_Exam_Question_1_1_a" (pred_fun_arities, antecedents, succedent, proof)))
    // Checking get_assumptions and pick new name
    let nested_macro_use =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
        let succedent = Neg S
        let proof =
            let l1 = Assumption "Premise"
            let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
            let l3 = DblNegE (Imp (S, R)) l2
            MT S l3 (Assumption "Neg_R")
        // checkProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, antecedents, succedent, proof) true
        File.AppendAllText(filePath, (ppBoxProver "test_of_getAssumptions_and_pickFreeAssumptionName" (pred_fun_arities, antecedents, succedent, proof)))
    ()


// printBoxProverProof ()

let printNormalizedCNFProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    let testCNFNormalize formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        let (pred_fun_arities1, antecedents1, succedent1, proof1) = proofschema1
        let normalized_proof1 = normalizeProof proof1
        let (pred_fun_arities2, antecedents2, succedent2, proof2) = proofschema2
        let normalized_proof2 = normalizeProof proof2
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

// printNormalizedCNFProof ()

// let printFocusedDerivationsproof () =
//     let proof1 =
//         let omega = [Con (Pred ("P", []), Pred ("Q", []))]
//         let succedent = Con (Pred ("Q", []), Pred ("P", []))
//         let proof_opt = iterativeDeepening 100 (([], omega), (Active, succedent))
//         match proof_opt with
//         | Some p ->
//             printfn "PROOF OF:  * ; %s ==> %s ; *\n%A" (String.concat ", " (List.map ppFormula omega)) (ppFormula succedent) p
//         | None -> printfn "Got None ... :("
//     let proof2 =
//         // ~(phi \/ psi) , |- (~ phi) /\ (~ psi)
//         let omega = [Imp (Dis (Pred ("P", []), Pred ("Q", [])), Bot)]
//         let succedent = Con (Imp (Pred ("P", []), Bot), Imp (Pred ("Q", []), Bot))
//         let proof_opt = iterativeDeepening 2000 (([], omega), (Active, succedent))
//         match proof_opt with
//         | Some p ->
//             printfn "PROOF OF:  * ; %s ==> %s ; *\n%A" (String.concat ", " (List.map ppFormula omega)) (ppFormula succedent) p
//         | None -> printfn "Got None ... :("
//     ()
// printFocusedDerivationsproof ()

// iterativeDeepeningWithProof max_depth (proof_refs : Map<Formula, Proof>) (succedent : Formula)

let printGeneratedProofsAndCheck () = 
    let max_depth = 200
    let generateAndCheckProof proof_name (pred_fun_arities, antecedents, succedent) print_on_success =

        let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
        printfn "Generating proof."
        let proof_refs =
            Map.toList antecedents
            |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
            |> Map.ofList
        let (inv_proof, proof) =
            match iterativeDeepeningWithProof max_depth proof_refs succedent with
            | Some proofs -> proofs
            | None -> failwithf "COULD NOT FIND PROOF - %s" proof_and_sequent
        
        let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
        
        try
            check false (pred_fun_arities, antecedents, succedent, proof)
            printfn "\u001b[32m✓\u001b[0m %s" proof_and_sequent
            if print_on_success then printfn "%s" (ppBoxProof box_proof)
        with
            | CheckingError(error_msg, active_assumptions, proof, formula_opt) ->
                printfn "\u001b[31mERROR\u001b[0m - %s" proof_and_sequent
                printfn "\t%s"error_msg
                printfn "\t\tActive assumptions: %s" (String.concat "," (Map.toList active_assumptions |> List.map snd |> List.map ppFormula))
                if Option.isSome formula_opt then printfn "\t\tFormula: %s" (ppFormula (Option.get formula_opt))
                printfn "\t\tProof:\n%s" (ppBoxProof box_proof)
            | ProofError (error_msg, final_formula) ->
                printfn "%s %s" error_msg (ppFormula final_formula)
                printfn "\t\tProof:\n%s" (ppBoxProof box_proof)
            | ex -> printfn "Unknown error: %s" ex.Message
    printfn "\n============ TESTING OF proof generator ============"
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    printfn "\nProofs from LICS Assignments:"
    // LICS Assignment 1 
    //          (1.2.1(b))
    let check_1_2_1_b =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        generateAndCheckProof "Proof Exercise 1.2.1(b)" (pred_fun_arities, antecedents, succedent) true
    //          (1.2.1(f))
    let check_1_2_1_f =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        generateAndCheckProof "Proof Exercise 1.2.1(f)" (pred_fun_arities, antecedents, succedent) true

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    let check_1_2_1_y =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0));("R", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Dis (Con (P, Q), Con (P, R)))]
        let succedent = Con (P, Dis (Q, R))

        generateAndCheckProof "Proof Exercise 1.2.1(y)" (pred_fun_arities, antecedents, succedent) true

    // let check_dbl_neg_i =
    //     let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
    //     let antecedents = Map.ofList [("Prem", P)]
    //     let succedent = Imp (Imp (P, Bot), Bot)

    //     generateAndCheckProof "Proof DblNegI" (pred_fun_arities, antecedents, succedent) true
    
    let check_neg_e =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.ofList [("Prem1", Imp (P, Bot)); ("Prem2", P)]
        let succedent = Bot

        generateAndCheckProof "Proof NegE" (pred_fun_arities, antecedents, succedent) true

    //Exercise 1.2.3(n) (DOES NOT WORK AT THE MOMENT)
    // let check_1_2_3_n =
    //     let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
    //     let antecedents = Map.ofList [("Prem", Con (P, Q))]
    //     // let succedent = Neg (Dis (Neg P, Neg Q))
    //     let succedent = Imp (Dis (Imp (P, Bot), Imp (Q, Bot)), Bot)

    //     // let proof =
    //     //     let bot3 =
    //     //         let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
    //     //         let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
    //     //         DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * Proof
    //     //     NegI (("Dis", Dis (Neg P, Neg Q)), bot3)

    //     generateAndCheckProof "Proof Exercise 1.2.3(n)" (pred_fun_arities, antecedents, succedent) true

    //Exercise 1.2.3(q) (USES CLASSICAL RULES)
    // let check_1_2_3_q =
    //     let pred_fun_arities = Map.ofList [("P", (PredType, 0)); ("Q", (PredType, 0)); ("R", (PredType, 0))]
    //     let antecedents = Map.empty
    //     let succedent = Dis (Imp (P, Q), Imp (Q, R))

    //     let proof =
    //         let l1 = LEM Q
    //         let l4 = Assumption "Q"
    //         let l5 = ImpI (("P", P), Assumption "Q")
    //         let l6 = DisI1 (l5, Imp (Q, R))

    //         let l9 = NegE (Assumption "Q", Assumption "neg_Q")
    //         let l10 = BotE (l9, R)
    //         let l11 = ImpI (("Q", Q), l10)
    //         let l12 = DisI2 (Imp (P, Q), l11)
    //         DisE (l1, ("Q", l6), ("neg_Q", l12))
    //     checkProof "Proof Exercise 1.2.3(q)" (pred_fun_arities, antecedents, succedent, proof) true

    // //Exercise 2.3.1(a) (USES FIRST ORDER RULES)
    // let check_2_3_1_a =
    //     let pred_fun_arities = Map.ofList [("0", (FunType, 0))]
    //     let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
    //     let antecedents = Map.ofList [("Prem", assumption_f)]
    //     let succedent = Eq (Fun ("0", []), Var "x")
    //     let proof =
    //         EqE ((Eq (Var "y'", Var "x"), "y'"), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
    //     checkProof "Proof Exercise 2.3.1(a)" (pred_fun_arities, antecedents, succedent, proof) false

    // //Exercise 2.3.7(c) (USES FIRST ORDER RULES)
    // let check_2_3_7_c =
    //     let pred_fun_arities = Map.ofList [("P", (PredType, 2))]
    //     let antecedents = Map.ofList [("Premise", Exi ("x", All ("y", Pred ("P", [Var "x" ; Var "y"]))))]
    //     let succedent = All ("y", Exi ("x", Pred ("P", [Var "x" ; Var "y"])))
    //     let proof =
    //         let l1 = Assumption "Premise"
    //         let l3 = Assumption "Assump_ExiE"
    //         let l5 = AllE (l3, Var "y'")
    //         let l6 = ExiI (Pred ("P", [Var "x" ; Var "y'"]), l5, Var "x'", "x")
    //         let l7 = AllI (("y'", l6), "y")
    //         ExiE ("Assump_ExiE", l1, ("x'", l7))
    //     checkProof "Proof Exercise 2.3.7(c)" (pred_fun_arities, antecedents, succedent, proof) false

    // //Exercise 2.3.9(a) (USES FIRST ORDER RULES)
    // let check_2_3_9_a =
    //     let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("Q", (PredType, 1))]
    //     let antecedents = Map.ofList [("Premise", Exi ("x", Imp (S, Q_pred "x")))]
    //     let succedent = Imp (S, Exi ("x", Q_pred "x"))
    //     let proof =
    //         let l1 = Assumption "Premise"
    //         let l2 = Assumption "Assump_ExiI"
    //         let l3 = Assumption "Assump_S"
    //         let b1 = ExiI (Q_pred "x", ImpE (l2, l3), Var "x'", "x")
    //         let b2 = ImpI (("Assump_S", S), b1)
    //         ExiE ("Assump_ExiI", l1, ("x'", b2))
    //     checkProof "Proof Exercise 2.3.9(a)" (pred_fun_arities, antecedents, succedent, proof) false

    // printfn "\nProofs from LICS Exam:"
    // // LICS Exam question that uses MT and Double negation (USES CLASSICAL RULES)
    // let check_Exam_question_MT_Double_negation_elim =
    //     let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
    //     let antecedents = Map.ofList [("Premise", Con (Imp (S, R), Imp (Neg T, Neg R)))]
    //     let succedent = Imp (S, T)
    //     let proof =
    //         let l1 = Assumption "Premise"
    //         let l2 = Assumption "Assump_S"
    //         let l3 = ConE1 l1
    //         let l4 = ImpE (l3, l2)
    //         let l5 = ConE2 l1
    //         let l6 = DblNegI R l4
    //         let l7 = MT (Neg T) l5 l6
    //         let l8 = DblNegE T l7
    //         ImpI (("Assump_S", S), l8)
    //     checkProof "LICS Exam Question 1.1(a)" (pred_fun_arities, antecedents, succedent, proof) true
    // // Checking get_assumptions and pick new name
    // let nested_macro_use = (USES FIRST ORDER RULES)
    //     let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
    //     let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
    //     let succedent = Neg S
    //     let proof =
    //         let l1 = Assumption "Premise"
    //         let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
    //         let l3 = DblNegE (Imp (S, R)) l2
    //         MT S l3 (Assumption "Neg_R")
    //     checkProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, antecedents, succedent, proof) true
    ()

// printGeneratedProofsAndCheck ()

let writeNormalizedCNFBoxProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let filePath = "cnf_proofs.elf"
    File.WriteAllText(filePath, "")
    let testCNFNormalize formula print_on_success test_name = 
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula
        let (pred_fun_arities1, antecedents1, succedent1, proof1) = proofschema1
        let normalized_proof1 = normalizeProof proof1
        let (pred_fun_arities2, antecedents2, succedent2, proof2) = proofschema2
        let normalized_proof2 = normalizeProof proof2
        File.AppendAllText(filePath, (ppBoxProver (test_name+"_forward") (pred_fun_arities1, antecedents1, succedent1, normalized_proof1)))
        File.AppendAllText(filePath, (ppBoxProver (test_name+"_backward") (pred_fun_arities2, antecedents2, succedent2, normalized_proof2)))
    
    let cnf1 =
        //~(P => (~(Q /\ (~P => Q))))
        let formula = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        testCNFNormalize formula true "CNF1"
    ()
writeNormalizedCNFBoxProof ()
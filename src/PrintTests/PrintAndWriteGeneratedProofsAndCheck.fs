module PrintAndWriteGeneratedProofsAndCheck

open ProofSyntax
open BoxProofSyntax
open BoxProverPrinter
open ProofChecker
open InversionDerivation
open System.IO
open ProofNormalization
open PNF

let printAndWriteGeneratedProofsAndCheck () =
    let max_depth = 2000
    let filePath = "generated/generated_proofs.elf"
    File.WriteAllText(filePath, "")
    let generateAndCheckProof proof_name (pred_fun_arities, parameters, antecedents, succedent) print_on_success =
        let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
        printfn "Generating proof."
        let proof_refs =
            Map.toList antecedents
            |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
            |> Map.ofList
        let proof =
            match iterativeDeepeningWithProof max_depth proof_refs succedent with
            | Some proof -> proof
            | None -> failwithf "COULD NOT FIND PROOF - %s" proof_and_sequent
        // printfn "InvProof:\n%A" inv_proof
        let box_proof = makeBoxProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        
        try
            check false (pred_fun_arities, parameters, antecedents, succedent, proof)
            printfn "\u001b[32m✓\u001b[0m %s" proof_and_sequent
            if print_on_success then printfn "%s" (ppBoxProof box_proof)
            File.AppendAllText(filePath, (ppBoxProver proof_name (pred_fun_arities, parameters, antecedents, succedent, proof)))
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
            | ConsistencyError (error_msg) ->
                printfn "%s" error_msg
            | ex -> printfn "Unknown error: %s" ex.Message
    
    let generateAndCheckClassicalProof proof_name (pred_fun_arities, parameters, antecedents, succedent) =
        let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
        printfn "Proving %s" proof_and_sequent
        let proof_refs =
            Map.toList antecedents
            |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
            |> Map.ofList
        printfn "Generating proof."
        let proof_opt = iterativeDeepeningWithProofClassical max_depth proof_refs succedent
        // let succedent = Imp (Imp (succedent, Bot), Bot)//Neg (Neg succedent)
        match proof_opt with
        | Some proof ->
            printfn "Proof:\n%s" (makeBoxProof (pred_fun_arities, parameters, antecedents, succedent, proof) |> ppBoxProof)
            printfn "Checked? %b" (check true (pred_fun_arities, parameters, antecedents, succedent, proof) = ())
        | None -> failwithf "Could not find classical proof %s|-%s" (String.concat "," (List.map ppFormula (Map.toList antecedents |> List.map snd))) (ppFormula succedent)
        // let normalized = normalizeProof proof
        // printfn "Proof Normalized:\n%s" (makeBoxProof (pred_fun_arities, antecedents, succedent, normalized) |> ppBoxProof)
        // printfn "Normalized Checked? %b" ((check true (pred_fun_arities, antecedents, succedent, normalized)) = ())
    
    printfn "\n============ TESTING OF proof generator ============"
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    let parameters = Map.empty
    printfn "\nProofs from LICS Assignments:"
    // LICS Assignment 1 
    //          (1.2.1(b))
    let check_1_2_1_b =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        generateAndCheckProof "Proof_Exercise_1_2_1_b_" (pred_fun_arities, parameters, antecedents, succedent) true
    //          (1.2.1(f))
    let check_1_2_1_f =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        generateAndCheckProof "Proof_Exercise_1_2_1_f_" (pred_fun_arities, parameters, antecedents, succedent) true

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    let check_1_2_1_y =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []));("R", (None, []))]
        let antecedents = Map.ofList [("Prem", Dis (Con (P, Q), Con (P, R)))]
        let succedent = Con (P, Dis (Q, R))

        generateAndCheckProof "Proof_Exercise_1_2_1_y" (pred_fun_arities, parameters, antecedents, succedent) true

    let check_neg_e =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.ofList [("Prem1", Imp (P, Bot)); ("Prem2", P)]
        let succedent = Bot

        generateAndCheckProof "Proof_NegE" (pred_fun_arities, parameters, antecedents, succedent) true
    let check_neg_e_proper =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.ofList [("Prem1", (Neg P)); ("Prem2", P)]
        let succedent = Bot

        generateAndCheckProof "Proof_NegE__proper" (pred_fun_arities, parameters, antecedents, succedent) true
    
    let check_dbl_neg_i =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.ofList [("Prem", P)]
        let succedent = Imp (Imp (P, Bot), Bot)

        generateAndCheckProof "Proof_DblNegI" (pred_fun_arities, parameters, antecedents, succedent) true

    let check_1_2_3_n =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Imp (Dis (Imp (P, Bot), Imp (Q, Bot)), Bot)
        generateAndCheckProof "Proof_Exercise_1_2_3_n_" (pred_fun_arities, parameters, antecedents, succedent) true


    //Exercise 1.2.3(n) (DOES NOT WORK AT THE MOMENT)
    let check_1_2_3_n_proper =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))
        generateAndCheckProof "Proof_Exercise_1_2_3_n_proper" (pred_fun_arities, parameters, antecedents, succedent) true
    
    // Intuitionistic demorgan laws
    // ~(phi \/ psi) , |- (~ phi) /\ (~ psi)
    let check_intuitionistic_demorgan_law1 =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Neg( Dis (P, Q)))]
        let succedent = Con (Neg P, Neg Q)
        generateAndCheckProof "check_intuitionistic_demorgan_law1" (pred_fun_arities, parameters, antecedents, succedent) true
    // (~ phi) /\ (~ psi) , |- ~(phi \/ psi)
    let check_intuitionistic_demorgan_law2 =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (Neg P, Neg Q))]
        let succedent = Neg( Dis (P, Q))
        generateAndCheckProof "check_intuitionistic_demorgan_law2" (pred_fun_arities, parameters, antecedents, succedent) true
    // (~ phi) \/ (~ psi) , |- ~(phi /\ psi)
    let check_intuitionistic_demorgan_law3 =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Dis (Neg P, Neg Q))]
        let succedent = Neg( Con (P, Q))
        generateAndCheckProof "check_intuitionistic_demorgan_law3" (pred_fun_arities, parameters, antecedents, succedent) true
    // Classical Demorgan Law
    // ( ~(phi /\ psi) , |- (~ phi) \/ (~ psi)
    let check_classic_demorgan_law3 =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem",  Neg( Con (P, Q)))]
        let succedent = Dis (Neg P, Neg Q)
        generateAndCheckClassicalProof "check_classic_demorgan_law" (pred_fun_arities, parameters, antecedents, succedent)

    
    let hard_sequent_test =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Dis (Imp (P, Q), Imp (Q, P))) ]
        let succedent = 
            Imp (
                Imp (
                    Dis (P, Q),
                    Con (P, Q)
                ),
                Dis (
                    Imp (Dis (P, Q), P),
                    Imp (Dis (P, Q), Q)
                )
            )
        generateAndCheckProof "hard_sequent_test" (pred_fun_arities, parameters, antecedents, succedent) true

    
    
    // //Exercise 1.2.3(q) (USES CLASSICAL RULES)
    let check_1_2_3_q =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, [])); ("R", (None, []))]
        let antecedents = Map.empty
        let succedent = Dis (Imp (P, Q), Imp (Q, R))
        generateAndCheckClassicalProof "Proof Exercise 1.2.3(q)" (pred_fun_arities, parameters, antecedents, succedent)
        // let proof =
        //     let l1 = LEM Q
        //     let l4 = Assumption "Q"
        //     let l5 = ImpI (("P", P), Assumption "Q")
        //     let l6 = DisI1 (l5, Imp (Q, R))

        //     let l9 = NegE (Assumption "Q", Assumption "neg_Q")
        //     let l10 = BotE (l9, R)
        //     let l11 = ImpI (("Q", Q), l10)
        //     let l12 = DisI2 (Imp (P, Q), l11)
        //     DisE (l1, ("Q", l6), ("neg_Q", l12))
        // checkProof "Proof Exercise 1.2.3(q)" (pred_fun_arities, antecedents, succedent, proof) true


    // [(⊤ → ⊤) ∧ (⊤ → P)] |- ¬Q ∨ P ∧ Q
    let check_maybe_stuck_proof =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (Imp (Top, Top), Imp (Top, P)))]
        let succedent = Dis (Neg Q, Con(P, Q))
        
        // generateAndCheckProof "check_maybe_stuck_proof" (pred_fun_arities, parameters, antecedents, succedent) true
        generateAndCheckClassicalProof "check_maybe_stuck_proof" (pred_fun_arities, parameters, antecedents, succedent)
        // generateAndCheckProof "check_maybe_stuck_proof" (pred_fun_arities, antecedents, succedent) true
        // generateAndCheckClassicalProof "check_maybe_stuck_proof" (pred_fun_arities, antecedents, succedent)

    
    let intuitionistically_provable_sequent =
        //¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ A ∨ (B → ⊥))
        //¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ ⊥ ∨ (B → ⊥)
        //¬(⊤ → B) ⊢ ⊤ ∧ ⊥ ∨ (B → ⊥)
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Neg(Imp(Top, Q)))]
        // let succedent = Dis (Con (Top, Bot), Imp (Q, Bot))
        let succedent = Dis(Bot,Imp (Q, Bot))
        
        generateAndCheckProof "intuitionistically_provable_sequent" (pred_fun_arities, parameters, antecedents, succedent) true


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
    //     let pred_fun_arities = Map.ofList [("S", (None, [])) ; ("Q", (PredType, 1))]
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

    printfn "\nProofs from LICS Exam:"
    // LICS Exam question that uses MT and Double negation (USES CLASSICAL RULES)
    let check_Exam_question_MT_Double_negation_elim =
        let pred_fun_arities = Set.empty, Map.ofList [("S", (None, [])) ; ("R", (None, [])) ; ("T", (None, []))]
        let antecedents = Map.ofList [("Premise", Con (Imp (S, R), Imp (Neg T, Neg R)))]
        let succedent = Imp (S, T)
        generateAndCheckClassicalProof "LICS Exam Question 1.1(a)" (pred_fun_arities, parameters, antecedents, succedent)
        // let proof =
        //     let l1 = Assumption "Premise"
        //     let l2 = Assumption "Assump_S"
        //     let l3 = ConE1 l1
        //     let l4 = ImpE (l3, l2)
        //     let l5 = ConE2 l1
        //     let l6 = DblNegI R l4
        //     let l7 = MT (Neg T) l5 l6
        //     let l8 = DblNegE T l7
        //     ImpI (("Assump_S", S), l8)
        // checkProof "LICS Exam Question 1.1(a)" (pred_fun_arities, antecedents, succedent, proof) true
    // Checking get_assumptions and pick new name
    let nested_macro_use = //(USES  CLASSICAL RULES)
        let pred_fun_arities = Set.empty, Map.ofList [("S", (None, [])) ; ("R", (None, [])) ; ("T", (None, []))]
        let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
        let succedent = Neg S
        generateAndCheckClassicalProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, parameters, antecedents, succedent)

    // let invalid_seq = //(USES  CLASSICAL RULES)
    //     let pred_fun_arities = Map.empty
    //     let antecedents = Map.ofList [("Premise", Top)]
    //     let succedent = Neg (Neg Bot)
    //     generateAndCheckClassicalProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, parameters, antecedents, succedent)
        // let proof =
        //     let l1 = Assumption "Premise"
        //     let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
        //     let l3 = DblNegE (Imp (S, R)) l2
        //     MT S l3 (Assumption "Neg_R")
        // checkProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, antecedents, succedent, proof) true

    // Glivenko check
    let glivenko_check = 
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.empty
        let succedent = Neg (Neg (Neg (Neg (Neg (Neg (Neg (Neg (Dis (P, Neg P)))))))))
        generateAndCheckProof "glivenko_check" (pred_fun_arities, parameters, antecedents, succedent) true

        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "OURS:\n%s" (ppBoxProof box_proof)
        // printfn "BOXPROVER:\n%A" (ppBoxProver "p" (pred_fun_arities, antecedents_to, succedent, proof_to_renaming))
        // let result_to_renaming   = check true proof_to_renaming
        // let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)
        ()
    
    let heuristics_check =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.empty
        let succedent = Imp (Neg (Neg P), P)
        try
            generateAndCheckProof "heuristics_check" (pred_fun_arities, parameters, antecedents, succedent) true
        with
        | _ -> printfn "heuristics_check failed as expected!"
    
    let glivenko_helper_forward =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Neg (Neg( Imp (P , Q))))]
        let succedent = Imp (P, Neg (Neg Q))
        generateAndCheckProof "glivenko_helper_forward" (pred_fun_arities, parameters, antecedents, succedent) true

    let glivenko_helper_backward =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Imp (P, Neg (Neg Q)))]
        let succedent = Neg (Neg( Imp (P , Q)))
        let proof = iterativeDeepeningWithProof 
        generateAndCheckProof "glivenko_helper_backward" (pred_fun_arities, parameters, antecedents, succedent) true

    ()
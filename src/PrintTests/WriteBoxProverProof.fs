module WriteBoxProverProof

open ProofSyntax
open BoxProofSyntax
open BoxProverPrinter
open System.IO
open ProofMacros

let writeBoxProverProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let parameters = Map.empty
    let filePath = "src/generated/box_prover_proofs.elf"

    let check_1_2_1_y =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []));("R", (None, []))]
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
        File.WriteAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_y" (pred_fun_arities, parameters, antecedents, succedent, proof)))
    
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    // LICS Assignment 1 
    //          (1.2.1(b))
    let check_1_2_1_b =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        let proof = ConI (ConE2 (Assumption "Prem"), ConE1 ( Assumption "Prem"))
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_b" (pred_fun_arities, parameters, antecedents, succedent, proof)))
    
    //          (1.2.1(f))
    let check_1_2_1_f =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        let proof = ImpI (("imp_assump", Con (P, Q)), ConE1 (Assumption "imp_assump"))
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_f" (pred_fun_arities, parameters, antecedents, succedent, proof)))

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    let check_1_2_1_y =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []));("R", (None, []))]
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
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_1_y" (pred_fun_arities, parameters, antecedents, succedent, proof)))

    //Exercise 1.2.3(n)
    let check_1_2_3_n =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))

        let proof =
            let bot3 =
                let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
                let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
                DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * Proof
            NegI (("Dis", Dis (Neg P, Neg Q)), bot3)
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_3_n" (pred_fun_arities, parameters, antecedents, succedent, proof)))


    //Exercise 1.2.3(q)
    let check_1_2_3_q =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, [])); ("R", (None, []))]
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
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_1_2_3_q" (pred_fun_arities, parameters, antecedents, succedent, proof)))

    // //Exercise 2.3.1(a)
    let check_2_3_1_a =
        let pred_fun_arities = Set.singleton "Uni", Map.ofList [("0", (Some "Uni", []))]
        let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
        let antecedents = Map.ofList [("Prem", assumption_f)]
        let succedent = Eq (Fun ("0", []), Var "x")
        let proof =
            EqE (("y'", Eq (Var "y'", Var "x")), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
        // checkProof "Proof Exercise 2.3.1(a)" (pred_fun_arities, parameters, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_2_3_1_a" (pred_fun_arities,  Map.ofList ["y", "Uni"; "x", "Uni"], antecedents, succedent, proof)))

    //Exercise 2.3.9(a)
    let check_2_3_9_a =
        let pred_fun_arities = Set.singleton "Uni", Map.ofList [("S", (None, [])) ; ("Q", (None, ["Uni"]))]
        let antecedents = Map.ofList [("Premise", Exi (("x", "Uni"), Imp (S, Q_pred "x")))]
        let succedent = Imp (S, Exi (("x", "Uni"), Q_pred "x"))
        let proof =
            let l1 = Assumption "Premise"
            let l2 = Assumption "Assump_ExiI"
            let l3 = Assumption "Assump_S"
            let b1 = ExiI (Q_pred "x", ImpE (l2, l3), Var "x'", "x")
            let b2 = ImpI (("Assump_S", S), b1)
            ExiE ("Assump_ExiI", l1, ("x'", b2))
        // checkProof "Proof Exercise 2.3.9(a)" (pred_fun_arities, parameters, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_Exercise_2_3_9_a" (pred_fun_arities, parameters, antecedents, succedent, proof)))

    // LICS Exam question that uses MT and Double negation
    let check_Exam_question_MT_Double_negation_elim =
        let pred_fun_arities = Set.empty, Map.ofList [("S", (None, [])) ; ("R", (None, [])) ; ("T", (None, []))]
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
        // checkProof "LICS Exam Question 1.1(a)" (pred_fun_arities, parameters, antecedents, succedent, proof) true
        File.AppendAllText(filePath, (ppBoxProver "LICS_Exam_Question_1_1_a" (pred_fun_arities, parameters, antecedents, succedent, proof)))
    // Checking get_assumptions and pick new name
    let nested_macro_use =
        let pred_fun_arities = Set.empty, Map.ofList [("S", (None, [])) ; ("R", (None, [])) ; ("T", (None, []))]
        let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
        let succedent = Neg S
        let proof =
            let l1 = Assumption "Premise"
            let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
            let l3 = DblNegE (Imp (S, R)) l2
            MT S l3 (Assumption "Neg_R")
        // checkProof "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, parameters, antecedents, succedent, proof) true
        File.AppendAllText(filePath, (ppBoxProver "test_of_getAssumptions_and_pickFreeAssumptionName" (pred_fun_arities, parameters, antecedents, succedent, proof)))
    let proof_using_cut_rule =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, [])); ("R", (None, []))]
        let antecedents = Map.ofList [("prem1", Con (P, R)); ("prem2", Imp (P, R)); ("prem3", Imp (R, Q))]
        let succedent = Q
        let proof =
            let p1 = Assumption "prem1"
            let p2 = Assumption "prem2"
            let p3 = Assumption "prem3"
            let proof_P = ConE1 p1
            let proof_P_imp_Q =
                let proof_R = ImpE (p2, Assumption "P")
                ImpE (p3, proof_R)
            Cut (proof_P, ("P", P, proof_P_imp_Q))
        // checkProof "Test of cut rule" (pred_fun_arities, parameters, antecedents, succedent, proof) false
        File.AppendAllText(filePath, (ppBoxProver "proof_using_cut_rule" (pred_fun_arities, parameters, antecedents, succedent, proof)))
    
    let ten_random_PCNF_proofs =
        let makeEquivalenceProofTesting prover f_ante f_suc =
            let signature = ProofUtilityFunctions.extractSignature f_ante
            let proof = prover (Assumption "Premise")
            let parameters = ProofUtilityFunctions.extractParametersProof (ProofUtilityFunctions.extractParametersFormula f_ante) proof
            (signature, parameters, Map.ofList ["Premise", f_ante], f_suc, proof)

        for i=0 to 10 do
            let rng = System.Random(i)
            let f = FormulaGenerator.generatorMediumPredicateLogicFormula rng
            let f_PCNF, toPCNF, fromPCNF = PNF.toPCNF f
            let proof_schema_to   = makeEquivalenceProofTesting toPCNF f f_PCNF
            let proof_schema_from = makeEquivalenceProofTesting fromPCNF f_PCNF f
            File.AppendAllText(filePath, ppBoxProver (sprintf "random%i_PCNF_proof_to" i) proof_schema_to)
            File.AppendAllText(filePath, ppBoxProver (sprintf "random%i_PCNF_proof_from" i) proof_schema_from)
    
    ()
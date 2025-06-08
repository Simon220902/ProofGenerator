module PrintLambda

open LambdaPrettyPrinter
open ProofSyntax
open ProofUtilityFunctions
open ProofChecker
open ProofMacros

let lambdaPPHelper proof_name (pred_fun_arities, parameters, antecedents, succedent, proof) =
    printfn "\n%s: %s" proof_name (ppSequent antecedents succedent)
    let active_variables = extractParametersFormulas antecedents
    let introTerm = proofToIntro pred_fun_arities active_variables antecedents proof
    let elimTerm = proofToElim pred_fun_arities active_variables antecedents proof
    printfn "LAMBDA INTRO:\n%s\n" (ppLambdaIntro introTerm)
    printfn "LAMBDA ELIM:\n%s\n" (ppLambdaElim elimTerm)
    printfn "Checking/Inferring the Intro/Elim terms:"
    let f =
        let initially_active_variables = extractParametersFormulas antecedents
        cp_consistency true pred_fun_arities initially_active_variables antecedents proof
    printfn "Checking intro term has type %s: %b" (ppFormula f) (LambdaPrettyPrinter.check antecedents introTerm f)
    printfn "Inferring type of elim term with type %s are they the same: %b" (ppFormula f) ((LambdaPrettyPrinter.infer antecedents elimTerm) = (Some f))

let printProofsAsLambda () = 
    printfn "\n============ Lambda Pretty Printer ============"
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
        let proof = ConI (ConE2 (Assumption "Prem"), ConE1 ( Assumption "Prem"))
        lambdaPPHelper "Proof Exercise 1.2.1(b)" (pred_fun_arities, parameters, antecedents, succedent, proof)
    //          (1.2.1(f))
    let check_1_2_1_f =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        let proof = ImpI (("imp_assump", Con (P, Q)), ConE1 (Assumption "imp_assump"))
        lambdaPPHelper "Proof Exercise 1.2.1(f)" (pred_fun_arities, parameters, antecedents, succedent, proof)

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
        lambdaPPHelper "Proof Exercise 1.2.1(y)" (pred_fun_arities, parameters, antecedents, succedent, proof)

    //Exercise 1.2.3(n)
    let check_1_2_3_n =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))

        let proof =
            let bot3 =
                let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
                let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
                DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * (pred_fun_arities, parameters, antecedents, succedent, proof)
            NegI (("Dis", Dis (Neg P, Neg Q)), bot3)
        lambdaPPHelper "Proof Exercise 1.2.3(n)" (pred_fun_arities, parameters, antecedents, succedent, proof)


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
        lambdaPPHelper "Proof Exercise 1.2.3(q)" (pred_fun_arities, parameters, antecedents, succedent, proof)

    // //Exercise 2.3.1(a)
    let check_2_3_1_a =
        let pred_fun_arities = Set.singleton "Uni", Map.ofList [("0", (Some "Uni", []))]
        let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
        let antecedents = Map.ofList [("Prem", assumption_f)]
        let succedent = Eq (Fun ("0", []), Var "x")
        let proof =
            EqE (("y'", Eq (Var "y'", Var "x")), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
        lambdaPPHelper "Proof Exercise 2.3.1(a)" (pred_fun_arities, Map.ofList ["x", "Uni"; "y", "Uni"], antecedents, succedent, proof)

    //Exercise 2.3.7(c)
    let check_2_3_7_c =
        let pred_fun_arities = Set.singleton "Uni", Map.ofList [("P", (None, ["Uni"; "Uni"]))]
        let antecedents = Map.ofList [("Premise", Exi (("x", "Uni"), All (("y", "Uni"), Pred ("P", [Var "x" ; Var "y"]))))]
        let succedent = All (("y", "Uni"), Exi (("x", "Uni"), Pred ("P", [Var "x" ; Var "y"])))
        let proof =
            let l1 = Assumption "Premise"
            let l3 = Assumption "Assump_ExiE"
            let l5 = AllE (l3, Var "y'")
            let l6 = ExiI (Pred ("P", [Var "x" ; Var "y'"]), l5, Var "x'", "x")
            let l7 = AllI ((("y'", "Uni"), l6), "y")
            ExiE ("Assump_ExiE", l1, ("x'", l7))
        lambdaPPHelper "Proof Exercise 2.3.7(c)" (pred_fun_arities, Map.add "y'" "Uni" parameters, antecedents, succedent, proof)

    //Exercise 2.3.9(a)
    let check_2_3_9_a =
        let pred_fun_arities = Set.singleton "Uni", Map.ofList [("S", (None, [])) ; ("Q", (None, ["Uni"]))]
        let antecedents = Map.ofList [("Premise", Exi (("x", "Uni"), Imp (S, Q_pred "x")))]
        let succedent = Imp (S, Exi (("x", "Uni"), Q_pred "x"))
        let proof =
            let l1 = Assumption "Premise"
            let l2 = Assumption "Assump_ExiE"
            let l3 = Assumption "Assump_S"
            let b1 = ExiI (Q_pred "x", ImpE (l2, l3), Var "x'", "x")
            let b2 = ImpI (("Assump_S", S), b1)
            ExiE ("Assump_ExiE", l1, ("x'", b2))
        lambdaPPHelper "Proof Exercise 2.3.9(a)" (pred_fun_arities, parameters, antecedents, succedent, proof)

    printfn "\nProofs from LICS Exam:"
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
        lambdaPPHelper "LICS Exam Question 1.1(a)" (pred_fun_arities, parameters, antecedents, succedent, proof)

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
        lambdaPPHelper "Test of getAssumptions and pickFreeAssumptionName" (pred_fun_arities, parameters, antecedents, succedent, proof)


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
        lambdaPPHelper "Test of cut rule" (pred_fun_arities, parameters, antecedents, succedent, proof)
    ()

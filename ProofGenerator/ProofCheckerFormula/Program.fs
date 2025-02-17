open ProofSyntax
open FreeAndSubstitute
open ProofChecker
open BoxProofSyntax
open CNF

let testOccursFreeIn () =
    printfn "\n============ TESTING OF occursFreeIn ============"
    let printTest test_name expected got var formula =
        let status = if expected = got then "\u001b[32m✓\u001b[0m" else "\u001b[31m✗\u001b[0m"
        let occur_or_not = if expected then "does occur" else "does not occur"
        printfn "%-1s | %-6s | %-1s | %-14s free in %s" status test_name var occur_or_not (ppFormula formula)

    let test1 = 
        let formula = Pred ("P", [Var "x"])
        let test1 = occursFreeIn "x" formula
        printTest "Test1" true test1 "x" formula

    let test2 = 
        let formula = Pred ("P", [Var "y"])
        let test2 = occursFreeIn "x" formula
        printTest "Test2" false test2 "x" formula

    let test3 = 
        let formula = Exi ("x", Pred ("P", [Var "x"]))
        let test3 = occursFreeIn "x" formula
        printTest "Test3" false test3 "x" formula

    let test4 = 
        let formula = Exi ("y", Pred ("P", [Var "x"]))
        let test4 = occursFreeIn "x" formula
        printTest "Test4" true test4 "x" formula

    let test5 = 
        let formula = All ("y", Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"])))
        let test5 = occursFreeIn "x" formula
        printTest "Test5" true test5 "x" formula

    let test6 = 
        let formula = All ("x", Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"])))
        let test6 = occursFreeIn "x" formula
        printTest "Test6" false test6 "x" formula

    let test7 = 
        let formula = Dis (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"]))
        let test7 = occursFreeIn "x" formula
        printTest "Test7" true test7 "x" formula

    let test8 = 
        let formula = Dis (Pred ("P", [Var "y"]), Pred ("Q", [Var "z"]))
        let test8 = occursFreeIn "x" formula
        printTest "Test8" false test8 "x" formula

    let test9 = 
        let formula = Neg (Pred ("P", [Var "x"]))
        let test9 =  occursFreeIn "x" formula
        printTest "Test9" true test9 "x" formula

    let test10 = 
        let formula = Imp (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"]))
        let test10 = occursFreeIn "x" formula
        printTest "Test10" true test10 "x" formula

    let test11 = 
        let formula = Imp (Pred ("P", [Var "y"]), Pred ("Q", [Var "z"]))
        let test11 = occursFreeIn "x" formula
        printTest "Test11" false test11 "x" formula

    let test12 = 
        let formula = Eq (Var "x", Fun ("f", [Var "y"]))
        let test12 = occursFreeIn "x" formula
        printTest "Test12" true test12 "x" formula

    let test13 = 
        let formula = Eq (Var "a", Var "b")
        let test13 = occursFreeIn "x" formula
        printTest "Test13" false test13 "x" formula

    let test14 = 
        let formula = All ("y", Exi ("z", Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "z"]))))
        let test14 = occursFreeIn "x" formula
        printTest "Test14" true test14 "x" formula

    let test15 = 
        let formula = All ("x", Exi ("z", Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "z"]))))
        let test15 = occursFreeIn "x" formula
        printTest "Test15" false test15 "x" formula

    let test16 = 
        let formula = Exi ("z", Eq (Var "x", Var "z"))
        let test16 = occursFreeIn "x" formula
        printTest "Test16" true test16 "x" formula

    let test17 = 
        let formula = Exi ("x", Eq (Var "x", Var "y"))
        let test17 = occursFreeIn "x" formula
        printTest "Test17" false test17 "x" formula

    let test18 = 
        let formula = Con (All ("x", Pred ("P", [Var "x"])), Pred ("Q", [Var "x"]))
        let test18 = occursFreeIn "x" formula
        printTest "Test18" true test18 "x" formula

    let test19 = 
        let formula = Con (All ("x", Pred ("P", [Var "x"])), All ("y", Pred ("Q", [Var "y"])))
        let test19 = occursFreeIn "x" formula
        printTest "Test19" false test19 "x" formula

    let test20 = 
        let formula = Con (Pred ("P", [Var "x"; Var "y"]), Exi ("y", Pred ("Q", [Var "y"])))
        let test20 = occursFreeIn "y" formula
        printTest "Test20" true test20 "y" formula

    let test21 =
        let formula = All ("x", Pred ("P", [Var "x" ; Var "y"]))
        let test21 = occursFreeIn "y" formula
        printTest "Test21" true test21 "y" formula
    ()

let testSubstitute () =
    printfn "\n============ TESTING OF substitute ============"
    let printTest test_name expected got term var formula =
        let status = if expected = got then "\u001b[32m✓\u001b[0m" else "\u001b[31m✗\u001b[0m"
        let is_equivalent = if expected = got then "≡" else "≢"
        let substitute_str =
            let orignal_substitue = sprintf "(%s)[%s/%s]" (ppFormula formula) (ppTerm term) var
            sprintf "%-24s %s %s" orignal_substitue is_equivalent (ppFormula got)

        printfn "%-1s | %-6s | %s" status test_name substitute_str

    let test1 =
        let formula = Pred ("P", [Var "x"])
        let expected = Pred ("P", [Var "y"])
        let term = Var "y"
        let v    = "x"
        let result = substitute term v formula
        printTest "Test1" expected result term v formula
    
    let test2 =
        let formula = Pred ("P", [Var "z"])
        let expected = Pred ("P", [Var "z"])
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        printTest "Test2" expected result term v formula

    let test3 =
        let formula = Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"]))
        let expected = Con (Pred ("P", [Var "z"]), Pred ("Q", [Var "y"]))
        let term = Var "z"
        let v = "x"
        let result = substitute term v formula
        printTest "Test3" expected result term v formula

    let test4 =
        let formula = Dis (Pred ("P", [Var "a"]), Pred ("Q", [Var "b"]))
        let expected = Dis (Pred ("P", [Fun ("f", [Var "x"])]), Pred ("Q", [Var "b"]))
        let term = Fun ("f", [Var "x"])
        let v = "a"
        let result = substitute term v formula
        printTest "Test4" expected result term v formula

    let test5 =
        let formula = Imp (Pred ("P", [Var "x"]), Pred ("Q", [Var "x"]))
        let expected = Imp (Pred ("P", [Var "y"]), Pred ("Q", [Var "y"]))
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        printTest "Test5" expected result term v formula

    let test6 =
        let formula = All ("x", Pred ("P", [Var "x"]))
        let expected = All ("x", Pred ("P", [Var "x"]))
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        printTest "Test6" expected result term v formula

    let test7 =
        let formula = Exi ("y", Pred ("P", [Var "x"]))
        let expected = Exi ("y", Pred ("P", [Var "z"]))
        let term = Var "z"
        let v = "x"
        let result = substitute term v formula
        printTest "Test7" expected result term v formula

    let test8 =
        let formula = Eq (Var "x", Var "y")
        let expected = Eq (Var "z", Var "y")
        let term = Var "z"
        let v = "x"
        let result = substitute term v formula
        printTest "Test8" expected result term v formula

    let test9 =
        let formula = Neg (Pred ("P", [Var "x"]))
        let expected = Neg (Pred ("P", [Var "y"]))
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        printTest "Test9" expected result term v formula

    let test10 =
        let formula = Con (Neg (Pred ("P", [Var "x"])), Top)
        let expected = Con (Neg (Pred ("P", [Fun ("f", [Var "y"])])), Top)
        let term = Fun ("f", [Var "y"])
        let v = "x"
        let result = substitute term v formula
        printTest "Test10" expected result term v formula

    let test11 =
        let formula = Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "z"]))
        let expected = Con (Pred ("P", [Var "y"]), Pred ("Q", [Var "z"]))
        let term = Var "y"
        let v    = "x"
        let result = substitute term v formula
        printTest "Test11" expected result term v formula

    let test12 =
        let formula = Dis (Pred ("P", [Var "a"]), Pred ("Q", [Var "x"]))
        let expected = Dis (Pred ("P", [Var "a"]), Pred ("Q", [Var "b"]))
        let term = Var "b"
        let v    = "x"
        let result = substitute term v formula
        printTest "Test12" expected result term v formula

    let test13 =
        let formula = Eq (Var "x", Var "z")
        let expected = Eq (Var "b", Var "z")
        let term = Var "b"
        let v    = "x"
        let result = substitute term v formula
        printTest "Test13" expected result term v formula

    let test14 =
        let formula = Eq (Fun ("f", [Var "x"]), Var "z")
        let expected = Eq (Fun ("f", [Var "y"]), Var "z")
        let term = Var "y"
        let v    = "x"
        let result = substitute term v formula
        printTest "Test14" expected result term v formula

    let test15 =
        let formula = Con (All ("x", Pred ("P", [Var "x"])), Pred ("Q", [Var "y"]))
        let expected = Con (All ("x", Pred ("P", [Var "x"])), Pred ("Q", [Var "z"]))
        let term = Var "z"
        let v    = "y"
        let result = substitute term v formula
        printTest "Test15" expected result term v formula

    let test16 =
        let formula = All ("x", Pred ("P", [Var "y"; Var "x"]))
        let expected = All ("x'", Pred ("P", [Var "x"; Var "x'"]))
        let term = Var "x"
        let v    = "y"
        let result = substitute term v formula
        printTest "Test16" expected result term v formula

    let test17 =
        let formula = Exi ("x", Exi ("x'", Pred ("P", [Var "y"; Var "x"; Var "x'"])))
        let expected = Exi ("x''", Exi("x'''", Pred ("P", [Fun ("f", [Var "x" ; Var "x'"]); Var "x''"; Var "x'''"])))
        let term = Fun ("f", [Var "x" ; Var "x'"])
        let v    = "y"
        let result = substitute term v formula
        printTest "Test17" expected result term v formula
    
    let test18 =
        let formula = All ("x", All("x'", Pred ("P", [Var "y";Var "x";Var "x'"])))
        let expected = All ("x'", All("x''", Pred ("P", [Fun ("f", [Var "x"]); Var "x'"; Var "x''"])))
        let term = Fun ("f", [Var "x"])
        let v    = "y"
        let result = substitute term v formula
        printTest "Test18" expected result term v formula

    ()

let testProofChecker () = 
    printfn "\n============ TESTING OF proof checker ============"
    let checkProof proof_name (pred_fun_arities, antecedents, succedent, proof) classical =
        let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
        try
            check classical (pred_fun_arities, antecedents, succedent, proof)
            printfn "\u001b[32m✓\u001b[0m %s" proof_and_sequent
            let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
            printfn "%s" (ppBoxProof box_proof)
        with
            | CheckingError(error_msg, active_assumptions, proof, formula_opt) ->
                printfn "\u001b[31mERROR\u001b[0m - %s" proof_and_sequent
                printfn "\t%s"error_msg
                printfn "\t\tActive assumptions: %s" (String.concat "," (Map.toList active_assumptions |> List.map snd |> List.map ppFormula))
                if Option.isSome formula_opt then printfn "\t\tFormula: %s" (ppFormula (Option.get formula_opt))
                printfn "\t\tProof (we don't have pretty printing): %A" proof
            | ex -> printfn "Unknown error: %s" ex.Message


    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])

    // P, Q |- P /\ Q
    let check1 =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("P", P); ("Q",Q)]
        let succedent = Con (P, Q)
        let proof =
            ConI (
                Assumption "P", Assumption "Q"
            )
        checkProof "Proof1" (pred_fun_arities, antecedents, succedent, proof) false

    let check2 =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Con (P, Q))]
        let succedent = Imp (P, Q)
        let proof =
            ImpI (
                ("Imp_assump", P), ConE2 (Assumption "Premise")
            )
        checkProof "Proof2" (pred_fun_arities, antecedents, succedent, proof) false

    printfn "\nChecking of other Intuitionistic and derived rules:"
    // Check rules
    let check_DblNegE =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Neg (Neg P))]
        let succedent = P
        let proof = DblNegE P (Assumption "Premise")
        checkProof "DblNegE check" (pred_fun_arities, antecedents, succedent, proof) true

    let check_DblNegI =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Neg (Neg P)
        let proof = DblNegI P (Assumption "Premise")
        checkProof "DblNegI check" (pred_fun_arities, antecedents, succedent, proof) false

    let check_LEM =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Dis (P, Neg P)
        let proof = LEM P
        checkProof "LEM check" (pred_fun_arities, antecedents, succedent, proof) true

    let check_MT =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("R", (PredType, 0))]
        let antecedents = Map.ofList [("imp", Imp (P, R)); ("neg_R", Neg R)]
        let succedent = Neg P
        let proof = MT P (Assumption "imp") (Assumption "neg_R")
        checkProof "MT check" (pred_fun_arities, antecedents, succedent, proof) true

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

let testImplFree () =
    let checkCNFProof proof_name (pred_fun_arities, antecedents, succedent, proof) =
        let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
        try
            printfn "%s" proof_and_sequent
            let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
            printfn "%s" (ppBoxProof box_proof)
            check true (pred_fun_arities, antecedents, succedent, proof)
            printfn "DID IT PROOF CHECK? \u001b[32m✓\u001b[0m"
            // let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
            // printfn "%s" (ppBoxProof box_proof)
        with
            | CheckingError(error_msg, active_assumptions, proof, formula_opt) ->
                printfn "\u001b[31mERROR\u001b[0m - %s" proof_and_sequent
                printfn "\t%s"error_msg
                printfn "\t\tActive assumptions: %s" (String.concat "," (Map.toList active_assumptions |> List.map snd |> List.map ppFormula))
                if Option.isSome formula_opt then printfn "\t\tFormula: %s" (ppFormula (Option.get formula_opt))
                printfn "\t\tProof (we don't have pretty printing): %A" proof
            | ex -> printfn "Unknown error: %s" ex.Message


    let direct_implication =
        let formula = Imp (Pred ("P", []), Pred ("Q", []))
        let proof_of_formula = Assumption "Premise"
        let proof = impl_free formula proof_of_formula
        
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent = Dis (Neg (Pred ("P", [])), Pred ("Q", []))
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        
        checkCNFProof "Direct implication" (pred_fun_arities, antecedents, succedent, proof)
    
    let neg_direct_implication =
        let formula = Neg (Imp (Pred ("P", []), Pred ("Q", [])))
        let proof_of_formula = Assumption "Premise"
        let proof = impl_free formula proof_of_formula
        
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent = Neg (Dis (Neg (Pred ("P", [])), Pred ("Q", [])))
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        
        checkCNFProof "Negated implication" (pred_fun_arities, antecedents, succedent, proof)
    ()

// testOccursFreeIn ()
// testSubstitute ()
// testProofChecker ()
testImplFree ()
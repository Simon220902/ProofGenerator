namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open ProofUtilityFunctions
open NewNameFunctions
open CNF
open ProofChecker
open BoxProofSyntax
open ProofMacros
open Substitute


[<TestFixture>]
type TestProofCheckerMacros () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let parameters = Map.empty
    [<Test>]
    member this.TestDblNegE () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.ofList [("Premise", Neg (Neg P))]
        let succedent = P
        let proof = DblNegE P (Assumption "Premise")
        let result = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.TestDblNegI () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Neg (Neg P)
        let proof = DblNegI P (Assumption "Premise")
        let result = check false (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.TestLEM () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []))]
        let antecedents = Map.empty
        let succedent = Dis (P, Neg P)
        let proof = LEM P
        let result = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.TestMT () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("R", (None, []))]
        let antecedents = Map.ofList [("imp", Imp (P, R)); ("neg_R", Neg R)]
        let succedent = Neg P
        let proof = MT P (Assumption "imp") (Assumption "neg_R")
        let result = check false (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.TestNestedMacroUse () =
        let pred_fun_arities = Set.empty, Map.ofList [("S", (None, [])) ; ("R", (None, [])) ; ("T", (None, []))]
        let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
        let succedent = Neg S
        let proof =
            let l1 = Assumption "Premise"
            let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
            let l3 = DblNegE (Imp (S, R)) l2
            MT S l3 (Assumption "Neg_R")
        let result = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.DeMorgansLawNegDisForward () =
        let phi = P
        let psi = Q
        let formula = Neg (Dis (phi, psi))
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Con (Neg phi, Neg psi)
        let proof = DeMorgansLawNegDisForward phi psi (Assumption "Premise")
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let result = check false (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 


    [<Test>]
    member this.DeMorgansLawNegDisBackward () =
        let phi = P
        let psi = Q
        let formula = Con (Neg phi, Neg psi)
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Neg (Dis (phi, psi))
        let proof = DeMorgansLawNegDisBackward phi psi (Assumption "Premise")
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let result = check false (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 


    [<Test>]
    member this.DeMorgansLawNegConForward () =
        let phi = P
        let psi = Q
        let formula = Neg (Con (phi, psi))
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = (Dis (Neg phi, Neg psi))
        let proof = DeMorgansLawNegConForward phi psi (Assumption "Premise")
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let result = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 
    
    [<Test>]
    member this.DeMorgansLawNegConBackward () =
        let phi = P
        let psi = Q
        let formula = Dis (Neg phi, Neg psi)
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Neg (Con (phi, psi))
        let proof = DeMorgansLawNegConBackward phi psi (Assumption "Premise")
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let result = check false (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result
    [<Test>]
    member this.impToDis () =
        let phi = P
        let psi = Q
        let formula = Imp (phi, psi)
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Dis (Neg phi, psi)
        let proof = impToDis phi psi (Assumption "Premise")
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let result = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result
    [<Test>]
    member this.disToImp () =
        let phi = P
        let psi = Q
        let formula = Dis (Neg phi, psi)
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Imp (phi, psi)
        let proof = disToImp phi psi (Assumption "Premise")
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let result = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.Null result 
    

[<TestFixture>]
type TestProofCheckerSomeProofs () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    
    [<Test>]
    member this.check1 () = 
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let antecedents = Map.ofList [("P", P); ("Q",Q)]
        let succedent = Con (P, Q)
        let proof =
            ConI (
                Assumption "P", Assumption "Q"
            )
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.check2 () = 
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])) ; ("Q", (None, []))]
        let antecedents = Map.ofList [("Premise", Con (P, Q))]
        let succedent = Imp (P, Q)
        let proof =
            ImpI (
                ("Imp_assump", P), ConE2 (Assumption "Premise")
            )
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.check_1_2_1_b () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        let proof = ConI (ConE2 (Assumption "Prem"), ConE1 ( Assumption "Prem"))
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 
    //          (1.2.1(f))
    [<Test>]
    member this.check_1_2_1_f () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        let proof = ImpI (("imp_assump", Con (P, Q)), ConE1 (Assumption "imp_assump"))
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    [<Test>]
    member this.check_1_2_1_y () =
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
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    //Exercise 1.2.3(n)
    [<Test>]
    member this.check_1_2_3_n () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))

        let proof =
            let bot3 =
                let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
                let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
                DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * Proof
            NegI (("Dis", Dis (Neg P, Neg Q)), bot3)
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 


    //Exercise 1.2.3(q)
    [<Test>]
    member this.check_1_2_3_q () =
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
        let result = check true (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    // //Exercise 2.3.1(a)
    [<Test>]
    member this.check_2_3_1_a () =
        let pred_fun_arities = Set.singleton "Uni", Map.ofList [("0", (Some "Uni", []))]
        let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
        let antecedents = Map.ofList [("Prem", assumption_f)]
        let succedent = Eq (Fun ("0", []), Var "x")
        let proof =
            EqE (("y'", Eq (Var "y'", Var "x")), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
        let result = check false (pred_fun_arities, Map.ofList ["x", "Uni"; "y", "Uni"], antecedents, succedent, proof)
        Assert.Null result 

    //Exercise 2.3.7(c)
    [<Test>]
    member this.check_2_3_7_c () =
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
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    //Exercise 2.3.9(a)
    [<Test>]
    member this.check_2_3_9_a () =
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
        let result = check false (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

    [<Test>]
    member this.check_Exam_question_MT_Double_negation_elim () =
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
        let result = check true (pred_fun_arities, Map.empty, antecedents, succedent, proof)
        Assert.Null result 

[<TestFixture>]
type TestTestOverlapingParameters () =
    let Px = Pred ("P", [Var "x"])
    let P = Pred ("P", [])
    let Qx = Pred ("Q", [Var "x"])
    let Q = Pred ("Q", [])
    [<Test>]
    member this.TestFail1 () =
        let antecedent = Pred ("P", [Var "x"])
        let succedent = All (("x", "Uni"), Pred ("P", [Var "x"]))
        let antecedents = Map.ofList [("premise", antecedent)]
        let proof = AllI ((("x", "Uni"), (Assumption "premise")), "x")
        let signature = extractSignature antecedent
        // let boxProof = makeBoxProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        // printfn "1"
        // printfn "%s" (ppBoxProof boxProof)
        try
            check false (signature, Map.empty, antecedents, succedent, proof)
            Assert.Fail ()
        with
            |_ -> Assert.Pass ()  

    [<Test>]
    member this.TestConAllLeftRev () =
        let antecedent = All (("x", "Uni"), Con (Px, Q))
        let succedent = Con (All (("x", "Uni"), Px), Q)
        let l0 = Assumption "premise"
        let l1 = AllE (l0, Var "x")
        let l2 = ConE2 l1
        let l3 =
            let l2' = AllE (l0, Var "x")
            let l2'' = ConE1 l2'
            AllI ((("x", "Uni"), l2''), "x")
        let proof = ConI (l3, l2)
        let signature = extractSignature antecedent
        let antecedents = Map.ofList ["premise", antecedent]
        try
            check false (signature, Map.ofList ["x", "Uni"], antecedents, succedent, proof)
            Assert.Fail ()
        with
            |_ -> Assert.Pass ()  



    [<Test>]
    member this.TestConExiLeftRev () =
        let antecedent = Exi (("x", "Uni"), Con (Px, Q))
        let succedent = Con (Exi (("x", "Uni"), Px), Q)
        let l0 = Assumption "premise"
        let l1 = Assumption "Px_con_Q"
        let l2 = ConE1 l1
        let l3 = ExiI (Px, l2, Var "x", "x")
        let l4 = ConE2 l1
        let l5 = ConI (l3, l4)
        let proof = ExiE ("Px_con_Q", l0, ("x", l5))
        
        let signature = extractSignature antecedent
        let antecedents = Map.ofList ["premise", antecedent]
        // let boxProof = makeBoxProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        // printfn "3"
        // printfn "%s" (ppBoxProof boxProof)
        Assert.IsNull (check false (signature, Map.empty, antecedents, succedent, proof))

    [<Test>]
    member this.TestDisAllLeft () =     
        let box1_assump = "a1"
        let box2_assump = "a2"
        let l1 = Assumption "premise"
        let l2 = Assumption box1_assump
        // Var x'
        let l4 = AllE (l2, Var "x")
        let l5 = DisI1 (l4, Q)
        let l6 = AllI ((("x", "Uni"), l5), "x")
        let l7 = Assumption box2_assump
        // Var x'
        let l9 = DisI2 (Px, l7)
        let l10 = AllI ((("x", "Uni"), l9), "x")
        let l11 = DisE (l1, (box1_assump, l6), (box2_assump, l10))

        let antecedent = Dis (All (("x", "Uni"), Pred ("P", [Var "x"])), Pred ("Q", []))
        let succedent = All (("x", "Uni"), Dis (Pred ("P", [Var "x"]), Pred ("Q", [])))
        let signature = extractSignature antecedent
        let antecedents = Map.ofList ["premise", antecedent]
        // let boxProof = makeBoxProof (pred_fun_arities, antecedents, succedent, l11)
        // printfn "4"
        // printfn "%s" (ppBoxProof boxProof)
        Assert.IsNull (check false (signature, Map.empty, antecedents, succedent, l11))

    [<Test>]
    member this.TestImpExiRight () =  
        let box1_assump = "a1"
        let box2_assump = "a2"
        let box3_assump = "a3"
        let antecedent = Imp (P, Exi (("x", "Uni"), Qx))
        let succedent = Exi (("x", "Uni"), Imp (P, Qx))
        let newAssumptionName = makeVariableCreatorFun antecedent [] "macros_assumps" 
        let l1 = Assumption "premise"
        let l2 = Assumption box1_assump
        let l3 = Var "x"
        let l4 = Assumption box2_assump
        let l5 = ExiI (Imp (P, Qx), l4, Var "x", "x")
        let l6 = NegE (l5, l2)
        let l7 = NegI ((box2_assump, Imp (P, Qx)), l6)
        let l32 = negImpToDisNeg (Neg (Imp (P, Qx))) newAssumptionName l7
        let l33 = AllI ((("x", "Uni"), l32), "x")
        let l34 = AllE (l33, Var "x")
        let l35 = ConE1 l34
        let l36 = ImpE (l1, l35) 
        let l37 = Var "x" 
        let l38 = Assumption box3_assump
        let l39 = AllE (l33, Var "x")
        let l40 = ConE2 l39
        let l41 = NegE (l38, l40)
        let l42 = ExiE (box3_assump, l36, ("x", l41))
        let l43 = PBC ((box1_assump, Neg (Exi (("x", "Uni"), Imp (P, Qx)))), l42)
        let signature = extractSignature antecedent
        let antecedents = Map.ofList ["premise", antecedent]
        try
            check true (signature, Map.ofList ["x", "Uni"], antecedents, succedent, l43)
            Assert.Fail ()
        with
            |_ -> Assert.Pass ()  

    [<Test>]
    member this.TestImpExiLeft () =
        let l1 = Assumption "premise"
        let l2 = Var "x"
        let l3 = Assumption "imp_i_assump"
        let l4 = ExiI (Pred ("P", [Var "x"]), l3, Var "x", "x")
        let l5 = ImpE (l1, l4)
        let l6 = ImpI (("imp_i_assump", Pred ("P", [Var "x"])), l5)
        let l7 = AllI ((("x", "Uni"), l6), "x")
        let antecedent = Imp (Exi (("x", "Uni"), Pred ("P", [Var "x"])), Pred ("Q", []))
        let succedent = All (("x", "Uni"), Imp (Pred ("P", [Var "x"]), Pred ("Q", [])))
        let signature = extractSignature antecedent
        let antecedents = Map.ofList ["premise", antecedent]
        // let boxProof = makeBoxProof (pred_fun_arities, antecedents, succedent, l7)
        // printfn "6"
        // printfn "%s" (ppBoxProof boxProof)
        Assert.IsNull (check false (signature, Map.empty, antecedents, succedent, l7))
     
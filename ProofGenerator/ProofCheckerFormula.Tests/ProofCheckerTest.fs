namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open CNF
open ProofChecker
open BoxProofSyntax


[<TestFixture>]
type TestProofCheckerMacros () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    [<Test>]
    member this.TestDblNegE () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Neg (Neg P))]
        let succedent = P
        let proof = DblNegE P (Assumption "Premise")
        let result = check true (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.TestDblNegI () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Neg (Neg P)
        let proof = DblNegI P (Assumption "Premise")
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.TestLEM () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Dis (P, Neg P)
        let proof = LEM P
        let result = check true (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.TestMT () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("R", (PredType, 0))]
        let antecedents = Map.ofList [("imp", Imp (P, R)); ("neg_R", Neg R)]
        let succedent = Neg P
        let proof = MT P (Assumption "imp") (Assumption "neg_R")
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.TestNestedMacroUse () =
        let pred_fun_arities = Map.ofList [("S", (PredType, 0)) ; ("R", (PredType, 0)) ; ("T", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Imp (Neg (Imp (S, R)), T)) ; ("Neg_Neg_Neg_T", Neg (Neg ( Neg (T)))) ; ("Neg_R", Neg R)]
        let succedent = Neg S
        let proof =
            let l1 = Assumption "Premise"
            let l2 = MT (Neg (Imp (S, R))) l1 (DblNegE (Neg T) (Assumption "Neg_Neg_Neg_T"))
            let l3 = DblNegE (Imp (S, R)) l2
            MT S l3 (Assumption "Neg_R")
        let result = check true (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.DeMorgansLawNegDisForward () =
        let phi = P
        let psi = Q
        let formula = Neg (Dis (phi, psi))
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Con (Neg phi, Neg psi)
        let proof = DeMorgansLawNegDisForward phi psi (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)


    [<Test>]
    member this.DeMorgansLawNegDisBackward () =
        let phi = P
        let psi = Q
        let formula = Con (Neg phi, Neg psi)
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Neg (Dis (phi, psi))
        let proof = DeMorgansLawNegDisBackward phi psi (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)


    [<Test>]
    member this.DeMorgansLawNegConForward () =
        let phi = P
        let psi = Q
        let formula = Neg (Con (phi, psi))
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = (Dis (Neg phi, Neg psi))
        let proof = DeMorgansLawNegConForward phi psi (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let result = check true (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)
    
    [<Test>]
    member this.DeMorgansLawNegConBackward () =
        let phi = P
        let psi = Q
        let formula = Dis (Neg phi, Neg psi)
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent  = Neg (Con (phi, psi))
        let proof = DeMorgansLawNegConBackward phi psi (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)
    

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
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("P", P); ("Q",Q)]
        let succedent = Con (P, Q)
        let proof =
            ConI (
                Assumption "P", Assumption "Q"
            )
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.check2 () = 
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", Con (P, Q))]
        let succedent = Imp (P, Q)
        let proof =
            ImpI (
                ("Imp_assump", P), ConE2 (Assumption "Premise")
            )
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.check_1_2_1_b () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Con (Q, P)
        let proof = ConI (ConE2 (Assumption "Prem"), ConE1 ( Assumption "Prem"))
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)
    //          (1.2.1(f))
    [<Test>]
    member this.check_1_2_1_f () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.empty
        let succedent = Imp (Con (P, Q), P)
        let proof = ImpI (("imp_assump", Con (P, Q)), ConE1 (Assumption "imp_assump"))
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    // LICS Assignment 2
    //Exercise 1.2.1(y)
    [<Test>]
    member this.check_1_2_1_y () =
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
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    //Exercise 1.2.3(n)
    [<Test>]
    member this.check_1_2_3_n () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Prem", Con (P, Q))]
        let succedent = Neg (Dis (Neg P, Neg Q))

        let proof =
            let bot3 =
                let bot1 = NegE (ConE1 (Assumption "Prem"), Assumption "neg_P")
                let bot2 = NegE (ConE2 (Assumption "Prem"), Assumption "neg_Q")
                DisE (Assumption "Dis", ("neg_P", bot1), ("neg_Q", bot2)) //Proof * Proof * Proof
            NegI (("Dis", Dis (Neg P, Neg Q)), bot3)
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)


    //Exercise 1.2.3(q)
    [<Test>]
    member this.check_1_2_3_q () =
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
        let result = check true (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    // //Exercise 2.3.1(a)
    [<Test>]
    member this.check_2_3_1_a () =
        let pred_fun_arities = Map.ofList [("0", (FunType, 0))]
        let assumption_f = Con (Eq (Var "y", Fun ("0", [])), Eq (Var "y", Var "x"))
        let antecedents = Map.ofList [("Prem", assumption_f)]
        let succedent = Eq (Fun ("0", []), Var "x")
        let proof =
            EqE ((Eq (Var "y'", Var "x"), "y'"), ConE1 (Assumption "Prem"), ConE2 (Assumption "Prem"))
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    //Exercise 2.3.7(c)
    [<Test>]
    member this.check_2_3_7_c () =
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
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    //Exercise 2.3.9(a)
    [<Test>]
    member this.check_2_3_9_a () =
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
        let result = check false (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

    [<Test>]
    member this.check_Exam_question_MT_Double_negation_elim () =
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
        let result = check true (pred_fun_arities, antecedents, succedent, proof)
        Assert.That((result = ()), Is.True)

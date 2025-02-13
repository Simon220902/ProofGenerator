// open ProofChecker
open ProofSyntax
open FreeAndSubstitute

let printTest test_name expected got =
    if expected = got then printfn "\u001b[32m✓\u001b[0m : %s" test_name
    else printfn "\u001b[31mERROR\u001b[0m : %s" test_name

let test1 = 
    let formula = Pred ("P", [Var "x"])
    freeInFormula "x" formula
printTest "Test1" false test1

let test2 = 
    let formula = Pred ("P", [Var "y"])
    freeInFormula "x" formula
printTest "Test2" true test2

let testforalltrue =
    let formula = All ("x", Pred ("P", [Var "x" ; Var "y"]))
    freeInFormula "y" formula
printTest "Test For All (true)" true testforalltrue

// let checkProof proof_name (antecedents, succedent, proof) =
//     let proof_and_sequent = sprintf "%s: %s |- %s" proof_name (String.concat "," (Set.map ppFormula antecedents)) (ppFormula succedent)
//     try
//         check (antecedents, succedent, proof)
//         printfn "\u001b[32m✓\u001b[0m %s" proof_and_sequent
//     with
//         | CheckingError(error_msg, active_assumptions, proof, formula) ->
//             printfn "\u001b[31mERROR\u001b[0m - %s" proof_and_sequent
//             printfn "\t%s"error_msg
//             printfn "\t\tActive assumptions: %s" (String.concat "," (Set.map ppFormula active_assumptions))
//             printfn "\t\tFormula: %s" (ppFormula formula)
//             printfn "\t\tProof (we don't have pretty printing): %A" proof
//         | ex -> printfn "Unknown error: %s" ex.Message


// let P = Pred ("P", [])
// let Q = Pred ("Q", [])
// let R = Pred ("R", [])
// let S = Pred ("S", [])
// let T = Pred ("T", [])
// let Q_pred x = Pred ("Q", [Var x])

// // P, Q |- P /\ Q
// let check1 =
//     let antecedents = Set.ofList [P; Q]
//     let succedent = Con (P, Q)
//     let proof =
//         ConI (
//             Assumption P, Assumption Q
//         )
//     checkProof "Proof1" (antecedents, succedent, proof)

// let check2 =
//     let antecedents = Set.ofList [Con (P, Q)]
//     let succedent = Imp (P, Q)
//     let proof =
//         ImpI (
//             P, ConE2 (Assumption (Con (P, Q)))
//         )
//     checkProof "Proof2" (antecedents, succedent, proof)
// printfn "\nProofs from LICS Assignments:"
// // LICS Assignment 1 
// //          (1.2.1(b))
// let check_1_2_1_b =
//     let antecedents = Set.ofList [Con (P, Q)]
//     let succedent = Con (Q, P)
//     let proof = ConI (ConE2 (Assumption ( Con (P, Q))), ConE1 ( Assumption ( Con (P, Q))))
//     checkProof "Proof Exercise 1.2.1(b)" (antecedents, succedent, proof)
// //          (1.2.1(f))
// let check_1_2_1_f =
//     let antecedents = Set.ofList []
//     let succedent = Imp (Con (P, Q), P)
//     let proof = ImpI (Con (P, Q), ConE1 (Assumption( Con (P, Q))))
//     checkProof "Proof Exercise 1.2.1(f)" (antecedents, succedent, proof)

// // LICS Assignment 2
// //Exercise 1.2.1(y)
// let check_1_2_1_y =
//     let antecedents = Set.ofList [Dis (Con (P, Q), Con (P, R))]
//     let succedent = Con (P, Dis (Q, R))

//     let proof =
//         let prem = Assumption (Dis (Con (P, Q), Con (P, R)))
//         let box_ass_p_q = ConI (
//             ConE1 (Assumption (Con (P, Q))),
//             DisI1 (ConE2 (Assumption (Con (P, Q))), R))
//         let box_ass_p_r = ConI (
//             ConE1 (Assumption (Con (P, R))),
//             DisI2 (Q, ConE2 (Assumption (Con (P, R)))))
//         DisE (prem, box_ass_p_q, box_ass_p_r)
//     checkProof "Proof Exercise 1.2.1(y)" (antecedents, succedent, proof)

// //Exercise 1.2.3(n)
// let check_1_2_3_n =
//     let antecedents = Set.ofList [Con (P, Q)]
//     let succedent = Neg (Dis (Neg P, Neg Q))

//     let proof =
//         let bot3 =
//             let bot1 = NegE (ConE1 (Assumption (Con (P, Q))), Assumption (Neg P))
//             let bot2 = NegE (ConE2 (Assumption (Con (P, Q))), Assumption (Neg Q))
//             DisE (Assumption (Dis (Neg P, Neg Q)), bot1, bot2) //Proof * Proof * Proof
//         NegI (Dis (Neg P, Neg Q), bot3)
//     checkProof "Proof Exercise 1.2.3(n)" (antecedents, succedent, proof)

// //Exercise 1.2.3(q)
// let check_1_2_3_q =
//     let antecedents = Set.ofList []
//     let succedent = Dis (Imp (P, Q), Imp (Q, R))

//     let proof =
//         let l1 = LEM Q
//         let l2 = Assumption Q
//         let l3 = Assumption P
//         let b1 = l2
//         let l4 = ImpI (P, b1)
//         let c1 = DisI1 (l4, Imp (Q, R))
//         let l5 = Assumption (Neg Q)
//         let l6 = l2
//         let l7 = NegE (l6, l5)
//         let b2 = BotE (l7, R)
//         let l8 = ImpI (Q, b2)
//         let c2 = DisI2 (Imp (P, Q), l8)
//         DisE (l1, c1, c2)
//     checkProof "Proof Exercise 1.2.3(q)" (antecedents, succedent, proof)

// //Exercise 2.3.1(a)
// let check_2_3_1_a =
//     let assumption_f = Con (Eq (Var "y", Const "0"), Eq (Var "y", Var "x"))
//     let antecedents = Set.ofList [assumption_f]
//     let succedent = Eq (Const "0", Var "x")
//     let proof =
//         EqE (ConE2 (Assumption assumption_f), ConE1 (Assumption assumption_f), Eq (Const "0", Var "x"))
//     checkProof "Proof Exercise 2.3.2(a)" (antecedents, succedent, proof)

// //Exercise 2.3.7(c)
// let check_2_3_7_c =
//     let antecedents = Set.ofList [Exi ("x", All ("y", Pred ("P", [Var "x" ; Var "y"])))]
//     let succedent = All ("y", Exi ("x", Pred ("P", [Var "x" ; Var "y"])))
//     let proof =
//         let prem = Assumption (Exi ("x", All ("y", Pred ("P", [Var "x" ; Var "y"]))))
//         let l2  = Assumption (All ("y", Pred ("P", [Var "x'" ; Var "y"])))
//         let b1 = ExiI (AllE (l2, Var "y'"), Var "x'", "x") //of Proof * Term * VarName
//         let b2 = AllI (("y'", b1), "y")
//         ExiE (prem, ("x'", b2))
//     checkProof "Proof Exercise 2.3.7(c)" (antecedents, succedent, proof)

// //Exercise 2.3.9(a)
// let check_2_3_9_a =
//     let antecedents = Set.ofList [Exi ("x", Imp (S, Q_pred "x"))]
//     let succedent = Imp (S, Exi ("x", Q_pred "x"))
//     let proof =
//         let l1 = Assumption (Exi ("x", Imp (S, Q_pred "x")))
//         let l2 = Assumption (Imp (S, Q_pred "x'"))
//         let l3 = Assumption S
//         let b1 = ExiI (ImpE (l2, l3), Var "x'", "x")
//         let b2 = ImpI (S, b1)
//         ExiE (l1, ("x'", b2))

//     checkProof "Proof Exercise 2.3.9(a)" (antecedents, succedent, proof)

// printfn "\nProofs from LICS Exam:"
// // LICS Exam question that uses MT and Double negation
// let check_Exam_question_MT_Double_negation_elim =
//     let antecedents = Set.ofList [Con (Imp (S, R), Imp (Neg T, Neg R))]
//     let succedent = Imp (S, T)
//     let proof =
//         let l1 = Assumption (Con (Imp (S, R), Imp (Neg T, Neg R)))
//         let l2 = Assumption S
//         let l3 = ConE1 l1
//         let l4 = ImpE (l3, l2)
//         let l5 = ConE2 l1
//         let l6 = DblNegI l4
//         let l7 = MT (l5, l6)
//         let l8 = DblNegE l7
//         ImpI (S, l8)
//     checkProof "LICS Exam Question 1.1(a)" (antecedents, succedent, proof)


namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open PNF
open ProofChecker
open BoxProofSyntax
open ProofNormalization

[<TestFixture>]
type TestRenaming () =

    [<Test>]
    member this.ImpAll () =
        let formula = Imp (All ("x", Pred ("P", [Var "x"])), All ("x", Pred ("Q", [Var "x"])))
        let succedent = Imp (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ConAll () =
        let formula = Con (All ("x", Pred ("P", [Var "x"])), All ("x", Pred ("Q", [Var "x"])))
        let succedent = Con (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.DisAll () =
        let formula = Dis (All ("x", Pred ("P", [Var "x"])), All ("x", Pred ("Q", [Var "x"])))
        let succedent = Dis (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.ConNegAll () =
        let formula = Dis (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x", Pred ("Q", [Var "x"]))))
        let succedent = Dis (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ImpExi () =
        let formula = Imp (Exi ("x", Pred ("P", [Var "x"])), Exi ("x", Pred ("Q", [Var "x"])))
        let succedent = Imp (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ConExi () =
        let formula = Con (Exi ("x", Pred ("P", [Var "x"])), Exi ("x", Pred ("Q", [Var "x"])))
        let succedent = Con (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.DisExi () =
        let formula = Dis (Exi ("x", Pred ("P", [Var "x"])), Exi ("x", Pred ("Q", [Var "x"])))
        let succedent = Dis (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.ConNegExi () =
        let formula = Dis (Neg (Exi ("x", Pred ("P", [Var "x"]))), Neg (Exi ("x", Pred ("Q", [Var "x"]))))
        let succedent = Dis (Neg (Exi ("x", Pred ("P", [Var "x"]))), Neg (Exi ("x'", Pred ("Q", [Var "x'"]))))
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)


[<TestFixture>]
type TestPNF () =
    [<Test>]
    member this.ConAll () =
        let formula = Con (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    [<Test>]
    member this.DisAll () =
        let formula = Dis (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.NegAll () =
        let formula = Neg (All ("x", Pred ("P", [Var "x"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
      
    [<Test>]
    member this.ImpAll () =
        let formula = Imp (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let box_proof = makeBoxProof proof_from_renaming
        
        // printfn "BOXPROVER:\n%A" (ppBoxProver "p" (pred_fun_arities, antecedents_to, succedent, proof_to_renaming))
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ConExi () =
        let formula = Con (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    [<Test>]
    member this.DisExi () =
        let formula = Dis (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        
        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "%s" (ppBoxProof box_proof)

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.NegExi () =
        let formula = Neg (Exi ("x", Pred ("P", [Var "x"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
      
    [<Test>]
    member this.ImpExi () =
        let formula = Imp (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "%s" (ppBoxProof box_proof)

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegNegAll () =
        let formula = Neg (Neg (All ("x", Pred ("P", [Var "x"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegConAll () =
        let formula = Neg (Con (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegDisExi () =
        let stand_in = Pred ("E", [])
        let formula = Neg (Dis (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"]))))
        // let formula = Neg (Dis (stand_in, Exi ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        // let box_proof = makeBoxProof proof_from_renaming
        // printfn "%s" (ppBoxProof box_proof)
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ConNegAll () =
        let formula =  Con (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.DisNegAll () =
        let formula =  Dis (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.ImpNegAll () =
        let formula =  Imp (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.DifficultTest () =
        let f1 = All ("a", Pred ("A", [Var "a"]))
        let f2 = Exi ("b", Pred ("B", [Var "b"]))
        let f3 = All ("c", Pred ("C", [Var "c"]))
        let f4 = Exi ("d", Pred ("D", [Var "d"]))
        let stand_in = Pred ("E", [])
        let formula = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        // let formula = Imp (Neg (Dis (f1, f2)), stand_in)
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "OURS:\n%s" (ppBoxProof box_proof)

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.DifficultTestAllTheWay () =
        let f1 = All ("x", Pred ("A", [Var "x"]))
        let f2 = Exi ("x", Pred ("B", [Var "x"]))
        let f3 = All ("x", Pred ("C", [Var "x"]))
        let f4 = Exi ("x", Pred ("D", [Var "x"]))
        let formula = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        let proof_to_pcnf, proof_from_renaming = pcnfEquvilenceProof formula true

        // let box_proof = makeBoxProof proof_to_pcnf
        // printfn "OURS:\n%s" (ppBoxProof box_proof)

        let result_to_pcnf       = check true proof_to_pcnf
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_pcnf)
        Assert.IsNull(result_from_renaming)
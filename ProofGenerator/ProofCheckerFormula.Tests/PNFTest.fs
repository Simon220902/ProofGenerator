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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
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
        let proof_to_renaming = renameQuantifiersEqProof (Assumption "Premise") formula actual_suc
        let proof_from_renaming = renameQuantifiersEqProof (Assumption "Premise") actual_suc formula 
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)


[<TestFixture>]
type TestPNF () =
    [<Test>]
    member this.ConAll () =
        let formula = Con (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let succedent = All ("x", All ("x'", Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "x'"]))))
        let actual_suc = toPNF Set.empty formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", succedent]
        let proof_to_renaming = 
            let p = toPnfEqProof (Assumption "Premise") formula actual_suc 
            (pred_fun_arities, antecedents_to, succedent, p) |> normalizeProof
        let proof_from_renaming = 
            let p = fromPnfEqProof (Assumption "Premise") actual_suc formula
            (pred_fun_arities, antecedents_from, formula, p) |> normalizeProof

        let box_proof = makeBoxProof (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        printfn "OURS:\n%A" (ppBoxProof box_proof)
        printfn "BOXPROVER:\n%A" (ppBoxProver "p" (pred_fun_arities, antecedents_to, succedent, proof_to_renaming))
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, succedent, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
      
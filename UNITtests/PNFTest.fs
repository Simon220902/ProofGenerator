namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open PNF
open ProofChecker
open BoxProofSyntax
open BoxProverPrinter
open ProofUtilityFunctions

[<TestFixture>]
type TestExtractTakenNamesP () =
    [<Test>]
    member this.TestEqI () =
        let eqi = EqI (Var "x")
        let taken_name = extractAllVariableNames eqi
        Assert.AreEqual (Set.singleton "x", taken_name)
    
    [<Test>]
    member this.TestEqE () =
        let eqe = EqE ((Eq (Var "a'", Var "b"), "c"), EqI (Var "d"), EqI (Var "e"))
        let taken_names = extractAllVariableNames eqe
        Assert.AreEqual (Set.ofList ["c"; "d"; "e"], taken_names)

[<TestFixture>]
type TestRenaming () =
    let makeEquivalenceProofTesting prover f_ante f_suc =
        let pred_fun_arities = extractPredFunArities f_ante
        let proof = prover (Assumption "Premise")
        let parameters = extractParametersProof (extractParametersFormula f_ante) proof
        (pred_fun_arities, parameters, Map.ofList ["Premise", f_ante], f_suc, proof)
    [<Test>]
    member this.TestRenamingEquivalenceProofs () = 
        for f in FormulaGenerator.FOL_formulas_for_testing do
            let f_renamed, toRenamed, fromRenamed = toRenamedQuantifiers f
            let proof_schema_to   = makeEquivalenceProofTesting toRenamed f f_renamed
            let proof_schema_from = makeEquivalenceProofTesting fromRenamed f_renamed f
            check true proof_schema_to |> Assert.IsNull 
            check true proof_schema_from |> Assert.IsNull
    
    [<Test>]
    member this.TestRenamingEquivalenceProofs1000Random () = 
        for i=0 to 1000 do
            let rng = Random(i)
            let f = FormulaGenerator.generatorMediumPredicateLogicFormula rng
            let f_renamed, toRenamed, fromRenamed = toRenamedQuantifiers f
            let proof_schema_to   = makeEquivalenceProofTesting toRenamed f f_renamed
            let proof_schema_from = makeEquivalenceProofTesting fromRenamed f_renamed f
            let (_, _, _, _, proof) = proof_schema_from
            check true proof_schema_to |> Assert.IsNull 
            check true proof_schema_from |> Assert.IsNull

[<TestFixture>]
type TestPNF () =
    let makeEquivalenceProofTesting prover f_ante f_suc =
        let pred_fun_arities = extractPredFunArities f_ante
        let proof = prover (Assumption "Premise")
        let parameters = extractParametersProof (extractParametersFormula f_ante) proof
        (pred_fun_arities, parameters, Map.ofList ["Premise", f_ante], f_suc, proof)
    [<Test>]
    member this.TestPNFEquivalenceProofs () = 
        for f in FormulaGenerator.FOL_formulas_for_testing do
            // let f_PNF, toPNF, fromPNF = toPNF f
            // let proof_to_PNF = toPNF (Assumption "Premise")
            // let proof_from_PNF = fromPNF (Assumption "Premise")
            // let pred_fun_arities = Map.ofList [("P", (None, [Unit])) ; ("Q", (None, [Unit]))]
            // let parameters_to_PNF = extractParametersProof (extractParametersFormula f) proof_to_PNF
            // let parameters_from_PNF = extractParametersProof (extractParametersFormula f_PNF) proof_from_PNF
            // let result_to_PNF   = check true (pred_fun_arities, parameters_to_PNF, Map.ofList ["Premise", f], f_PNF, proof_to_PNF)
            // let result_from_PNF = check true (pred_fun_arities, parameters_from_PNF, Map.ofList ["Premise", f_PNF], f, proof_from_PNF)
            let f_PNF, toPNF, fromPNF = toPNF f
            let proof_schema_to   = makeEquivalenceProofTesting toPNF f f_PNF
            let proof_schema_from = makeEquivalenceProofTesting fromPNF f_PNF f
            let (_, _, _, _, proof) = proof_schema_from
            check true proof_schema_to |> Assert.IsNull 
            check true proof_schema_from |> Assert.IsNull
    
    [<Test>]
    member this.TestPNFEquivalenceProofs1000Random () = 
        for i=0 to 1000 do
            let rng = Random(i)
            let f = FormulaGenerator.generatorMediumPredicateLogicFormula rng
            let f_PNF, toPNF, fromPNF = toPNF f
            let proof_schema_to   = makeEquivalenceProofTesting toPNF f f_PNF
            let proof_schema_from = makeEquivalenceProofTesting fromPNF f_PNF f
            let (_, _, _, _, proof) = proof_schema_from
            check true proof_schema_to |> Assert.IsNull 
            check true proof_schema_from |> Assert.IsNull

    [<Test>]
    member this.DifficultTest () =
        let f1 = All (("a", Unit), Pred ("A", [Var "a"]))
        let f2 = Exi (("b", Unit), Pred ("B", [Var "b"]))
        let f3 = All (("c", Unit), Pred ("C", [Var "c"]))
        let f4 = Exi (("d", Unit), Pred ("D", [Var "d"]))

        let f = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        let f_PNF, toPNF, fromPNF = toPNF f
        let proof_to_PNF = toPNF (Assumption "Premise")
        let proof_from_PNF = fromPNF (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("A", (None, [Unit])) ; ("B", (None, [Unit]));("C", (None, [Unit])) ; ("D", (None, [Unit]))]
        let parameters_to_PNF = extractParametersProof Set.empty proof_to_PNF
        let parameters_from_PNF = extractParametersProof Set.empty proof_from_PNF
        let result_to_PNF   = check true (pred_fun_arities, parameters_to_PNF, Map.ofList ["Premise", f], f_PNF, proof_to_PNF)
        let result_from_PNF = check true (pred_fun_arities, parameters_from_PNF, Map.ofList ["Premise", f_PNF], f, proof_from_PNF)
        
        Assert.IsNull result_to_PNF
        Assert.IsNull result_from_PNF

[<TestFixture>]
type TestPCNF () =
    let makeEquivalenceProofTesting prover f_ante f_suc =
        let pred_fun_arities = extractPredFunArities f_ante
        let proof = prover (Assumption "Premise")
        let parameters = extractParametersProof (extractParametersFormula f_ante) proof
        (pred_fun_arities, parameters, Map.ofList ["Premise", f_ante], f_suc, proof)

    [<Test>]
    member this.TestPCNFEquivalenceProofs () = 
        for f in FormulaGenerator.FOL_formulas_for_testing do
            let f_PCNF, toPCNF, fromPCNF = toPCNF f
            // let proof_to_PCNF = toPCNF (Assumption "Premise")
            // let proof_from_PCNF = fromPCNF (Assumption "Premise")
            // let pred_fun_arities = Map.ofList [("P", (None, [Unit])) ; ("Q", (None, [Unit]))]
            // let parameters_to_PCNF = extractParametersProof (extractParametersFormula f) proof_to_PCNF
            // let parameters_from_PCNF = extractParametersProof (extractParametersFormula f_PCNF) proof_from_PCNF
            // let result_to_PCNF   = check true (pred_fun_arities, parameters_to_PCNF, Map.ofList ["Premise", f], f_PCNF, proof_to_PCNF)
            // let result_from_PCNF = check true (pred_fun_arities, parameters_from_PCNF, Map.ofList ["Premise", f_PCNF], f, proof_from_PCNF)

            // Assert.IsNull result_to_PCNF
            // Assert.IsNull result_from_PCNF
            let proof_schema_to   = makeEquivalenceProofTesting toPCNF f f_PCNF
            let proof_schema_from = makeEquivalenceProofTesting fromPCNF f_PCNF f
            let (_, _, _, _, proof) = proof_schema_from
            check true proof_schema_to |> Assert.IsNull 
            check true proof_schema_from |> Assert.IsNull
    
    [<Test>]
    member this.TestPCNFEquivalenceProofs1000Random () = 
        for i=0 to 1000 do
            let rng = Random(i)
            let f = FormulaGenerator.generatorMediumPredicateLogicFormula rng
            let f_PCNF, toPCNF, fromPCNF = toPCNF f
            let proof_schema_to   = makeEquivalenceProofTesting toPCNF f f_PCNF
            let proof_schema_from = makeEquivalenceProofTesting fromPCNF f_PCNF f
            let (_, _, _, _, proof) = proof_schema_from
            check true proof_schema_to |> Assert.IsNull 
            check true proof_schema_from |> Assert.IsNull
    
    [<Test>]
    member this.DifficultTestAllTheWayToPCNF () =
        let f1 = All (("x", Unit), Pred ("A", [Var "x"]))
        let f2 = Exi (("x", Unit), Pred ("B", [Var "x"]))
        let f3 = All (("x", Unit), Pred ("C", [Var "x"]))
        let f4 = Exi (("x", Unit), Pred ("D", [Var "x"]))
        let f = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        let f_PCNF, toPCNF, fromPCNF = toPCNF f
        let proof_to_PCNF = toPCNF (Assumption "Premise")
        let proof_from_PCNF = fromPCNF (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("A", (None, [Unit])) ; ("B", (None, [Unit]));("C", (None, [Unit])) ; ("D", (None, [Unit]))]
        let parameters_to_PCNF = extractParametersProof Set.empty proof_to_PCNF
        let parameters_from_PCNF = extractParametersProof Set.empty proof_from_PCNF
        let proof_schema_to = (pred_fun_arities, parameters_to_PCNF, Map.ofList ["Premise", f], f_PCNF, proof_to_PCNF) |> ProofNormalization.normalizeProof
        let proof_schema_from = (pred_fun_arities, parameters_from_PCNF, Map.ofList ["Premise", f_PCNF], f, proof_from_PCNF) |> ProofNormalization.normalizeProof
        let result_to_PCNF   = check true proof_schema_to
        let result_from_PCNF = check true proof_schema_from

        // let boxproof = makeBoxProof proof_schema_to
        // printfn "%s" (ppBoxProof boxproof)
        // printfn "%s" (ppBoxProver "pnf" proof_schema_to)

        Assert.IsNull result_to_PCNF
        Assert.IsNull result_from_PCNF
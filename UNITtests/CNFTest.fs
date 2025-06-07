namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open ProofUtilityFunctions
open CNF
open ProofChecker
open BoxProofSyntax
open FormulaGenerator
open TruthTable


[<TestFixture>]
type TestImplFreeFormula () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    [<Test>]
    member this.DirectImplication () =
        let formula = Imp (P, Q)
        let expected = Dis (Neg P, Q)
        let result, _, _ = toIFF formula
        Assert.That((expected = result), Is.True)
    
    [<Test>]
    member this.NegImplication () =
        let formula = Neg (Imp (P, Q))
        let expected = Neg (Dis (Neg P, Q))
        let result, _, _  = toIFF formula
        Assert.That((expected = result), Is.True)
    
    [<Test>]
    member this.NoImplication () =
        let formula = Neg (Con (Dis(P, Q), Q))
        let expected = Neg (Con (Dis(P, Q), Q))
        let result, _, _  = toIFF formula
        Assert.That((expected = result), Is.True)
    
    // Test the rest of the propositional connectives of implFreeFormula, though it is quite a simple function that follows the book's implication very closely.

[<TestFixture>]
type TestImplFreeProofs () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let parameters = Map.empty
    let pred_fun_arities = Map.ofList [("P", (None, [])) ; ("Q", (None, []))]

    [<Test>]
    member this.TestMultipleIFFProofs () =
        let formulas = generateAllFormulasOfSize 6 [P; Q]
        for formula in formulas do
            let succedent, toIFFProof, fromIFFProof = toIFF formula

            let premise = Assumption "Premise"
            let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
            let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
            let proof_to_impl_free = toIFFProof premise
            let proof_from_impl_free = fromIFFProof premise

            let result_to_impl_free = check true (pred_fun_arities, parameters, antecedents_to_impl_free, succedent, proof_to_impl_free)
            let result_from_impl_free = check true (pred_fun_arities, parameters, antecedents_from_impl_free, formula, proof_from_impl_free)
            Assert.AreEqual (validFormulaUsingTruthTable formula, validFormulaUsingTruthTable succedent)
            Assert.IsNull result_to_impl_free
            Assert.IsNull result_from_impl_free
    
[<TestFixture>]
type TestNNFFormula () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    [<Test>]
    member this.TestPred () =
        let formula = P
        let result, _, _ = toNNF formula
        let expected = P
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestNegNeg () =
        let formula = Neg (Neg P)
        let result, _, _ = toNNF formula
        let expected = P
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestCon () =
        let formula = Con (Neg (Neg P), Q)
        let result, _, _ = toNNF formula
        let expected = Con (P, Q)
        Assert.AreEqual(expected, result)


    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let result, _, _ = toNNF formula
        let expected = Dis (P, Q)
        Assert.AreEqual(expected, result)



    [<Test>]
    member this.TestNegCon () =
        let formula = Neg (Con (P, Q))
        let result, _, _ = toNNF formula
        let expected = Dis (Neg P, Neg Q)
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestNegDis () =
        let formula = Neg (Dis (P, Q))
        let result, _, _ = toNNF formula
        let expected = Con (Neg P, Neg Q)
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestNegDisNegConCon () =
        let formula = Neg (Dis (Neg (Con (P, Q)), Con (Q, P)))
        let result, _, _ = toNNF formula
        let expected = Con (Con (P, Q), Dis (Neg Q, Neg P))
        Assert.AreEqual(expected, result)

[<TestFixture>]
type TestNNFProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let parameters = Map.empty
    let pred_fun_arities = Map.ofList [("P", (None, [])) ; ("Q", (None, []))]

    [<Test>]
    member this.TestMultipleNNFProofs () =
        let formulas = generateAllFormulasOfSize 6 [P; Q]
        for formula in formulas do
            let succedent, toNNFProof, fromNNFProof = toNNF formula

            let premise = Assumption "Premise"
            let proof_to_NNF = toNNFProof premise
            let proof_from_NNF = fromNNFProof premise

            let result_to_NNF = check true (pred_fun_arities, parameters, Map.ofList [("Premise", formula)], succedent, proof_to_NNF)
            let result_from_NNF = check true (pred_fun_arities, parameters, Map.ofList [("Premise", succedent)], formula, proof_from_NNF)
            Assert.AreEqual (validFormulaUsingTruthTable formula, validFormulaUsingTruthTable succedent)
            Assert.IsNull result_to_NNF
            Assert.IsNull result_from_NNF

[<TestFixture>]
type TestCNFFormula () =
    let P = Pred ("P", [])  
    let Q = Pred ("Q", [])
    
    [<Test>]
    member this.TestPred () =
        let formula = P
        let result, _, _ = toCNF formula
        let expected = P
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestNeg () =
        let formula = Neg P
        let result, _, _ = toCNF formula
        let expected = Neg P
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestCon () =
        let formula = Con (P, Q)
        let result, _, _ = toCNF formula
        let expected = Con (P, Q)
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let result, _, _ = toCNF formula
        let expected = formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestNegCon () =
        let formula = Con (Neg P, Neg Q)
        let result, _, _ = toCNF formula
        let expected = Con (Neg P, Neg Q)
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestConConDis () =
        let formula = Con (Con (P, Q), Dis (Neg Q, Neg P))
        let result, _, _ = toCNF formula
        let expected = Con (Con (P, Q), Dis (Neg Q, Neg P))
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestDisDisCon () =
        let formula = Dis (Dis (P, Q), Con (Q, P))
        let result, _, _ = toCNF formula
        let expected = Con(Dis (Dis (P, Q), Q), Dis (Dis (P, Q), P))
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestDisConDis () =
        let formula = Dis (Con (P, Q), Dis (Neg Q, Neg P))
        let result, _, _ = toCNF formula
        let expected = Con (Dis (P, Dis (Neg Q, Neg P)), Dis (Q, Dis (Neg Q, Neg P)))
        Assert.AreEqual(expected, result)

[<TestFixture>]
type TestCNFProof () =
    let P = Pred ("P", [])  
    let Q = Pred ("Q", [])
    let parameters = Map.empty
    let pred_fun_arities = Map.ofList [("P", (None, [])) ; ("Q", (None, []))]   

    [<Test>]
    member this.TestConCNFProofs () =
        let formula = Con (Dis (Con (P,Q), Neg Q), P)

        let succedent, toCNFProof, fromCNFProof = toCNF formula

        let premise = Assumption "Premise"
        let proof_to_CNF = toCNFProof premise
        let proof_from_CNF = fromCNFProof premise

        let result_to_CNF = check true (pred_fun_arities, parameters, Map.ofList [("Premise", formula)], succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, parameters, Map.ofList [("Premise", succedent)], formula, proof_from_CNF)

        Assert.IsNull result_to_CNF
        Assert.IsNull result_from_CNF

    [<Test>]
    member this.TestMultipleCNFProofs () =
        let formulas = generateAllFormulasOfSize 6 [P; Q]
        for formula in formulas do
            let succedent, toCNFProof, fromCNFProof = toCNF formula
            let counter_opt = equivalentFormulas formula succedent
            if counter_opt |> Option.isSome then Assert.Fail ()
            if Option.isSome counter_opt then Assert.Fail ()
            let premise = Assumption "Premise"
            let proof_to_CNF = toCNFProof premise
            let proof_from_CNF = fromCNFProof premise

            let result_to_CNF = check true (pred_fun_arities, parameters, Map.ofList [("Premise", formula)], succedent, proof_to_CNF)
            let result_from_CNF = check true (pred_fun_arities, parameters, Map.ofList [("Premise", succedent)], formula, proof_from_CNF)
            Assert.AreEqual (validFormulaUsingTruthTable formula, validFormulaUsingTruthTable succedent)
            Assert.IsNull result_to_CNF
            Assert.IsNull result_from_CNF
    
    [<Test>]
    member this.TestMultipleCNFValidityProofs () =
        let formulas = generateAllFormulasOfSize 6 [P; Q]
        for formula in formulas do
            let validity_proof_opt = constructProofCNF Map.empty formula
            let classical_counter_model_opt = validFormulaUsingCNF formula
            let is_valid_truth_table = validFormulaUsingTruthTable formula |> Option.isNone
            Assert.AreEqual (Option.isSome validity_proof_opt, is_valid_truth_table)
            Assert.AreNotEqual (Option.isSome validity_proof_opt, Option.isSome classical_counter_model_opt)
            match validity_proof_opt with
            | Some proof -> 
                check true (pred_fun_arities, parameters, Map.ofList [], formula, proof)
                |> Assert.IsNull 
            | None -> Assert.Pass ()
    
    [<Test>]
    member this.TestCNFFormulaEquivalence () =
        let formulas = generateAllFormulasOfSize 4 [P; Q]
        for formula in formulas do
            let _, (toCNFProofSch, fromCNFProofSch) = CNFFormulaEquivalence formula

            let result_to_CNF = check true toCNFProofSch
            let result_from_CNF = check true fromCNFProofSch

            Assert.IsNull result_to_CNF
            Assert.IsNull result_from_CNF

[<TestFixture>]
type TestCNFSequentProver () =
    let P = Pred ("P", [])  
    let Q = Pred ("Q", [])
    let pred_fun_arities = Map.ofList [("P", (None, [])) ; ("Q", (None, [])) ; ("U", (None, []))]  
    [<Test>]
    member this.TestZeroAntecedents () =
        let antecedents = []
        let succedent = Imp (P, Dis (P, Neg Q))
        let pred_fun_arities = extractPredFunArities succedent
        let proof_opt = constructProofCNF Map.empty succedent
        match proof_opt with
        | Some proof ->
            check true (pred_fun_arities, Map.empty, Map.empty, succedent, proof)
            |> Assert.IsNull
        | None -> failwithf "%s is invalid" (ppSequent ((List.mapi (fun i f -> (sprintf "assump%i" i, f)) antecedents) |> Map.ofList) succedent)

    [<Test>]
    member this.TestTwoAntecedents () =
        let antecedents = [Imp (Con(P, Q), Bot); Neg (Dis (Neg P, Neg Q))]
        let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
        let premises = antecedents |> List.mapi (fun i f -> (sprintf "premise%i" i), f) |> Map.ofList
        let succedent = Pred ("U", [])
        let proof_opt = constructProofCNF proof_refs succedent
        let pred_fun_arities = ["P", (None ,[]); "Q", (None ,[]); "U", (None ,[])] |> Map.ofList
        match proof_opt with
        | Some proof ->
            check true (pred_fun_arities, Map.empty, premises, succedent, proof)
            |> Assert.IsNull
        | None -> failwithf "%s is invalid" (ppSequent ((List.mapi (fun i f -> (sprintf "assump%i" i, f)) antecedents) |> Map.ofList) succedent)

    [<Test>]
    member this.TestInvalid () =
        let antecedents = [Imp (Con(P, Q), Pred ("U", [])); Neg (Dis (Neg P, Neg Q))]
        let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
        let succedent = Neg (Pred ("U", []))
        let proof_opt = constructProofCNF proof_refs succedent
        match proof_opt with
        | Some _ -> failwithf "%s is invalid, so no proof should be found" (ppSequent ((List.mapi (fun i f -> (sprintf "assump%i" i, f)) antecedents) |> Map.ofList) succedent)
        | None -> Assert.Pass ()

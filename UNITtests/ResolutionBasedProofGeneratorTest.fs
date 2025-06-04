namespace ProofCheckerFormula.Tests

open NUnit.Framework
open ProofSyntax
open Resolution
open Skolemization
open PNF
open ResolutionBasedProofGenerator
open ProofUtilityFunctions
open ProofChecker
open BoxProofSyntax
open InversionDerivation

[<TestFixture>]
type TestmoveAllQuantifiersInWards () =
    let P = Pred ("P", [Var "x"])
    let Q = Pred ("Q", [Var "x"])
    [<Test>]
    member this.Test1 () =
        let f = Imp (All (("x", Unit), P), Exi (("x", Unit), P))
        let f_snf = toSNF f 
        let f', proof_fun = moveAllQuantifiersInWards f_snf
        // printfn "%s" (ppFormula f')
        let proof = proof_fun (Assumption "Premise")
        let pred_fun_arities = extractPredFunArities f_snf
        let parameters_to_PCNF = extractParametersProof Set.empty proof
        let proof_schema = (pred_fun_arities, parameters_to_PCNF, Map.ofList ["Premise", f_snf], f', proof)
        
        // printfn "%s" (proof_schema |> makeBoxProof |> ppBoxProof)
        Assert.IsNull (check true proof_schema)

    [<Test>]
    member this.Test2 () =
        let f = Imp (All (("x", Unit), P), Exi (("x", Unit), P))
        let neg_f_snf, result = isValid f
        match result with
        | Some lst ->
            let f', proof_fun = (eliminateAllQuantifiers neg_f_snf lst) (Assumption "Premise")
            // printfn "%s" (ppFormula f')
            let proof = proof_fun
            let pred_fun_arities = extractPredFunArities f'
            let parameters_to_PCNF = extractParametersProof Set.empty proof
            let proof_opt = iterativeDeepeningWithProof 1000 (Map.ofList [f', proof]) Bot
            match proof_opt with
            | Some proof ->
                let proof_schema = (pred_fun_arities, parameters_to_PCNF, Map.ofList ["Premise", neg_f_snf], Bot, proof) //|> ProofNormalization.normalizeProof
                // printfn "%s" (proof_schema |> makeBoxProof |> ppBoxProof)
                Assert.IsNull (check true proof_schema)
            | None -> Assert.Fail ()
        | None -> Assert.Fail ()
    [<Test>]
    member this.Test3 () =
        let f = Imp (All (("x", Unit), P), Exi (("x", Unit), P))
        match proveFirstOrderLogicSequent [All (("x", Unit), P)] (Exi (("x", Unit), P)) with   
        | Some proof_schema ->
            let proof_schema = proof_schema |> ProofNormalization.normalizeProof
            // printfn "%s" (proof_schema |> makeBoxProof |> ppBoxProof)
            Assert.IsNull (check true proof_schema)
        | None -> Assert.Fail ()
    
    [<Test>]
    member this.Test4 () =
        match proveFirstOrderLogicSequent [P] (Neg (Neg P)) with   
        | Some proof_schema ->
            let proof_schema = proof_schema |> ProofNormalization.normalizeProof
            // printfn "%s" (proof_schema |> makeBoxProof |> ppBoxProof)
            Assert.IsNull (check true proof_schema)
        | None -> Assert.Fail ()
    
    [<Test>]
    member this.Test5 () =
        match proveFirstOrderLogicSequent [Exi (("x", Unit), All (("y", Unit), Pred ("R", [Var "x"; Var "y"])))] (All (("y", Unit), Exi (("x", Unit), Pred ("R", [Var "x"; Var "y"])))) with   
        | Some proof_schema ->
            let proof_schema = proof_schema |> ProofNormalization.normalizeProof
            // printfn "%s" (proof_schema |> makeBoxProof |> ppBoxProof)
            Assert.IsNull (check true proof_schema)
        | None -> Assert.Fail ()
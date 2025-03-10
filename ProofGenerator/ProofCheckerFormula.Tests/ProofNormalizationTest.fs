namespace ProofNormalization.Tests

open System
open NUnit.Framework
open ProofSyntax
open ProofChecker
open BoxProofSyntax
open ProofNormalization

[<TestFixture>]
type TestNormalization () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    [<Test>]
    member this.Test1 () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)); ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Dis (Q, P)
        let proof = DisE (DisI2 (Q, Assumption ("Premise")), ("Assump_name", ImpE (ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name")), Assumption "Premise")), ("Assump_name", ImpE (ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name")), Assumption "Premise")))
        let normalized_proof = normalizeProof (pred_fun_arities, antecedents, succedent, proof)
        // let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
        // printfn "OG:\n%s" (ppBoxProof box_proof)
        //let box_proof_n = makeBoxProof (pred_fun_arities, antecedents, succedent, normalized_proof)
        //printfn "Normalized:\n%s" (ppBoxProof box_proof_n)
        let result_unnormalized = check true (pred_fun_arities, antecedents, succedent, proof)
        let result_normalized = check true (pred_fun_arities, antecedents, succedent, normalized_proof)
        Assert.Null result_unnormalized
        Assert.Null result_normalized
    
    [<Test>]
    member this.Test2 () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)); ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Imp(P, Dis (Q, P))
        let proof = DisE (DisI1 (Assumption ("Premise"), Q), ("Assump_name", ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name"))), ("Assump_name", ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name"))))
        let normalized_proof = normalizeProof (pred_fun_arities, antecedents, succedent, proof)
        // let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
        // printfn "OG:\n%s" (ppBoxProof box_proof)
        // let box_proof_n = makeBoxProof (pred_fun_arities, antecedents, succedent, normalized_proof)
        // printfn "Normalized:\n%s" (ppBoxProof box_proof_n)
        let result_unnormalized = check true (pred_fun_arities, antecedents, succedent, proof)
        let result_normalized = check true (pred_fun_arities, antecedents, succedent, normalized_proof)
        Assert.Null result_unnormalized
        Assert.Null result_normalized
    
    [<Test>]
    member this.TestFailReplaceAssumption () =
        let pred_fun_arities = Map.ofList [("P", (PredType, 0)); ("Q", (PredType, 0))]
        let antecedents = Map.ofList [("Q", P)]
        let succedent = Imp(Q, Con(P, Q))
        let proof = ImpE (ImpI (("P", P), ImpI (("Q", Q), ConI (Assumption "P", Assumption "Q"))), Assumption "Q") ///(AssumpName * Formula) * Proof
        let normalized_proof = normalizeProof (pred_fun_arities, antecedents, succedent, proof)
        // let box_proof = makeBoxProof (pred_fun_arities, antecedents, succedent, proof)
        // printfn "OG:\n%s" (ppBoxProof box_proof)
        // let box_proof_n = makeBoxProof (pred_fun_arities, antecedents, succedent, normalized_proof)
        // printfn "Normalized:\n%s" (ppBoxProof box_proof_n)
        let result_unnormalized = check true (pred_fun_arities, antecedents, succedent, proof)
        let result_normalized = check true (pred_fun_arities, antecedents, succedent, normalized_proof)
        Assert.Null result_unnormalized
        Assert.Null result_normalized
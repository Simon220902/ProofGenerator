module PNFTestThatFailsProofChecking
open ProofSyntax
open PNF
open ProofChecker
open ProofUtilityFunctions

let makeEquivalenceProofTesting prover f_ante f_suc =
    let pred_fun_arities = extractPredFunArities f_ante
    let proof = prover (Assumption "Premise")
    let parameters = extractParametersProof (extractParametersFormula f_ante) proof
    (pred_fun_arities, parameters, Map.ofList ["Premise", f_ante], f_suc, proof)

let test1 () =
    //∀z. (∃z'. ∀t'. P(y)) ∨ Q(t) ∧ ∀t''. U(x) ⊢ ∀z. (∃z. ∀t. P(y)) ∨ Q(t) ∧ ∀t. U(x)
    let f = All (("z", Unit), Dis (Exi (("z", Unit), All (("t", Unit), Pred ("P", [Var "y"]))), Con (Pred ("Q", [Var "t"]), All (("t", Unit), Pred ("U", [Var "x"])))))
    let f_renamed, toRenamed, fromRenamed = toRenamedQuantifiers f
    // let proof_schema_to   = makeEquivalenceProofTesting toRenamed f f_renamed
    let proof_schema_from = makeEquivalenceProofTesting fromRenamed f_renamed f
    let (_, _, _, _, proof) = proof_schema_from
    // check true proof_schema_to |> Assert.IsNull 
    // try
    check true proof_schema_from 
    ()
let test2 () =
    let premise = Map.ofList ["premise", All (("x", Unit), Exi (("y", Unit), Pred ("P", [Var "x"])))]//all ([x] exi ([y] P(x)))
    let succedent = Exi (("y", Unit), Pred ("P", [Var "y"]))
    let pred_fun_arities = extractPredFunArities succedent
    let proof = AllE (Assumption "premise", Var "y")
    check true (pred_fun_arities, Map.ofList [("y", Unit)], premise, succedent, proof) 
    // with
    //     _ ->
    //         printfn "%A" proof//(proof_schema_from |> makeBoxProof |> ppBoxProof)
    //         printfn "%s" (proof_schema_from |> makeBoxProof |> ppBoxProof)
    //         Assert.Fail()
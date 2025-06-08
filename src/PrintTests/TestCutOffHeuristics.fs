module TestCutOffHeuristics

open ProofSyntax
open ProofChecker
open InversionDerivation
open BoxProofSyntax

let testClassicalProvedIntuitionistically () =
    let max_depth = 10000
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let generateAndCheckProof proof_name (pred_fun_arities, parameters, antecedents, succedent) print_on_success =
        let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
        printfn "Generating proof."
        let proof_refs =
            Map.toList antecedents
            |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
            |> Map.ofList
        let (inv_proof, proof) =
            //match iterativeDeepeningWithProof max_depth proof_refs succedent with
            let omega =
                Map.toList proof_refs
                |> List.map fst
            let newAssumptionName = NewNameFunctions.makeAssumptionCreatorFun (proof_refs |> Map.toList |> List.map snd) "AssumptionInversionProof"
            match searchProcedureWithProof newAssumptionName Map.empty max_depth proof_refs ((Set.empty, omega), (Active, succedent)) with
            | Found proofs -> proofs
            | CutOff -> failwithf "This can't be proven - %s" proof_and_sequent
            | MaxDepth -> failwithf "This was not proven (hit max depth) - %s" proof_and_sequent
        // printfn "InvProof:\n%A" inv_proof
        let box_proof = makeBoxProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        
        try
            check false (pred_fun_arities, parameters, antecedents, succedent, proof)
            printfn "\u001b[32m✓\u001b[0m %s" proof_and_sequent
            if print_on_success then printfn "%s" (ppBoxProof box_proof)
        with
            | CheckingError(error_msg, active_assumptions, proof, formula_opt) ->
                printfn "\u001b[31mERROR\u001b[0m - %s" proof_and_sequent
                printfn "\t%s"error_msg
                printfn "\t\tActive assumptions: %s" (String.concat "," (Map.toList active_assumptions |> List.map snd |> List.map ppFormula))
                if Option.isSome formula_opt then printfn "\t\tFormula: %s" (ppFormula (Option.get formula_opt))
                printfn "\t\tProof:\n%s" (ppBoxProof box_proof)
            | ProofError (error_msg, final_formula) ->
                printfn "%s %s" error_msg (ppFormula final_formula)
                printfn "\t\tProof:\n%s" (ppBoxProof box_proof)
            | ConsistencyError (error_msg) ->
                printfn "%s" error_msg
            | ex -> printfn "Unknown error: %s" ex.Message


    let check_classic_demorgan_law3 =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, []));("Q", (None, []))]
        let antecedents = Map.ofList [("Prem",  Neg( Con (P, Q)))]
        let succedent = Dis (Neg P, Neg Q)
        generateAndCheckProof "check_classic_demorgan_law" (pred_fun_arities, Map.empty, antecedents, succedent) true
    ()
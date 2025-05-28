module ProofCheckHelper

open ProofSyntax
open ProofChecker
open BoxProofSyntax

let checkProof_helper print_on_success proof_name (pred_fun_arities, parameters, antecedents, succedent, proof) classical =
    let proof_and_sequent = sprintf "%s: %s" proof_name (ppSequent antecedents succedent)
    let box_proof = makeBoxProof (pred_fun_arities, parameters, antecedents, succedent, proof)
    try
        check classical (pred_fun_arities, parameters, antecedents, succedent, proof)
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

let checkProof = checkProof_helper true
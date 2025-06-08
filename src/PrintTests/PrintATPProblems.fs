module PrintATPProblems

open ProofSyntax
open ProofUtilityFunctions
open ProofChecker
open InversionDerivation
open BoxProofSyntax
open ProofNormalization
open TruthTable
open CNF
open PNF

let printValuation valuation formula = 
    printf "When "
    let s =
        Map.toList valuation
        |> List.map (fun (pred_name, b) ->
            sprintf "%s is %b" pred_name b
        ) 
        |> String.concat ", "
    if evalFormula valuation formula then
        printfn "%s then %s does hold\n" s (ppFormula formula)
    else 
        printfn "%s then %s does not hold\n" s (ppFormula formula)

let printClassicCounter counter antecedents succedent = 
    printf "When "
    let s =
        Map.toList counter
        |> List.map (fun (pred_name, b) ->
            sprintf "%s is %b" pred_name b
        ) 
        |> String.concat ", "
    printfn "%s then %s does not hold\n" s (ppSequent antecedents succedent)

let proveCheckAndPrint exercise_name pred_fun_arities parameters antecedents succedent =
    let validProof antecedents succedent : Option<ClassicCounterProof> =
        let rec leftSide (antecedents : Formula List) : Formula option = 
            match antecedents with
            | [] -> None
            | f1::rst -> 
                match leftSide rst with
                | Some f2 -> Some (Con(f1, f2))
                | None -> Some f1
        match leftSide antecedents with
        | Some left_side -> Imp (left_side, succedent)
        | None -> succedent
        |> validFormulaUsingTruthTable
    let assump_antecedent = List.mapi (fun i f -> (sprintf "premise_%i" i, f)) antecedents
    let assumptions = Map.ofList assump_antecedent
    let proof_refs = assump_antecedent |> List.map (fun (n, f) -> (f, Assumption n)) |> Map.ofList
    printfn "Exercise %s:" exercise_name
    match iterativeDeepeningWithProof 1000 proof_refs succedent with
    | Some proof ->
        let proof_schema = (pred_fun_arities, parameters, assumptions, succedent, proof) |> normalizeProof
        printfn "%s" (ppSequent assumptions succedent)
        printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
        check false proof_schema
    | None -> 
        match iterativeDeepeningWithProofClassical 1000 proof_refs succedent with
        | Some proof ->
            let proof_schema = (pred_fun_arities, parameters, assumptions, succedent, proof) |> normalizeProof
            printfn "%s" (ppSequent assumptions succedent)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        | None -> 
            printfn "%s is not valid" (ppSequent assumptions succedent)
            let classical_counter_proof_opt = validProof antecedents succedent
            match classical_counter_proof_opt with
            | Some classical_counter_proof ->
                printClassicCounter classical_counter_proof assumptions succedent
            | None -> failwithf "Found no proof and no counter proof of %s" (ppSequent assumptions succedent)


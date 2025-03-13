module PrintAllSimpleProofsOfAutomatedSequents

open System.Diagnostics


open InversionFocusedDerivations
open FormulaGenerator
open ProofSyntax
open ProofChecker
open TruthTable

let filename = "provable_sequents.json"

open System.Text.Json
open System.Text.Json.Serialization
open ProofSyntax
(*
let writeProvableSequent () =
    let stopwatch = Stopwatch.StartNew()  // Start the stopwatch
    printf "\rFinding valid sequents: %s" "Incomplete" 
    
    // If we set it up to 3 it runs out of memory, we should probably use some stream
    // for both the json and file. Back of the napkin calculations gives that for
    // depth 3 the file will probably be larger than 5 gb.
    
    let lst = generateAllValidPropositionalFormulas 2 [Pred ("P", []); Pred ("Q", [])]
    printfn "\nFound %d valid sequents" lst.Length
    stopwatch.Stop()  // Stop the stopwatch
    printfn "Finding valid sequents took: %A minutes" stopwatch.Elapsed.TotalMinutes

    let stopwatch = Stopwatch.StartNew()  // Start the stopwatch
    printf "\rWriting valid sequents to file: %s" "Incomplete" 
    let options = JsonSerializerOptions()
    options.WriteIndented <- true
    options.Converters.Add(JsonFSharpConverter()) // Required for proper DU handling
    // Serialize
    let json = JsonSerializer.Serialize(lst, options)
    System.IO.File.WriteAllText(filename, json)
    printf "\rWriting valid sequents to file: %s" "Complete  "
    stopwatch.Stop()  // Stop the stopwatch
    printfn "Writing valid sequents took: %A minutes" stopwatch.Elapsed.TotalMinutes

    // printfn "JSON: %s" json

    // Deserialize
    // let loadedFormula = JsonSerializer.Deserialize<List<Formula*Formula>>(json, options)
    // printfn "LOADED FORMULA: %A" loadedFormula
*)

let proofTheStuff () =
    let stopwatch = Stopwatch.StartNew()  // Start the stopwatch
    printf "\rFinding sequents: %s" "Incomplete" 
    let lst = generateAllSequents 3 [Pred ("P", []); Pred ("Q", [])]
    let lst_len = lst.Length
    printf "\rFinding sequents: %s" "Complete  "
    printfn "\nFound %d sequents" lst_len
    stopwatch.Stop()  // Stop the stopwatch
    printfn "Finding valid sequents took: %A minutes" stopwatch.Elapsed.TotalMinutes

    let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))]

    let mutable intuitionistic = 0
    let mutable classical = 0
    let mutable valid_classical_failed = 0
    let mutable invalid_classical_failed = 0

    let mutable proof_stopwatch = Stopwatch.StartNew()
    let mutable last_proof_speed = 0.0
    let mutable latest_time = 0.0
    let intial_depth = 10000
    let intuitionistic_max_depth = 22
    let classical_max_depth = 25

    let rec generateAndCheckProofOfGeneratedSequentsTest i sequent_list = 
        match sequent_list with
        | head::tail ->
            if latest_time + 0.02 < proof_stopwatch.Elapsed.TotalSeconds then
                latest_time <- proof_stopwatch.Elapsed.TotalSeconds
                last_proof_speed <- ((float i) / proof_stopwatch.Elapsed.TotalSeconds)
            let (prem_lst, succedent) = head
            printf "\rTests to go: %-10d | %-12f proofs/sec." (lst_len - i) last_proof_speed
            let antecedents =
                match prem_lst with
                | [] -> Map.empty
                | prem::[] -> Map.ofList [("Prem", prem)]
                | _ -> failwith "Only expected one or zero antecedents"
            let proof_refs =
                Map.toList antecedents
                |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
                |> Map.ofList
            //let proof_opt =
            match iterativeDeepeningWithProof intial_depth proof_refs succedent with
            | Some proof -> 
                check false (pred_fun_arities, antecedents, succedent, proof)
                intuitionistic <- intuitionistic + 1
            | None -> 
                if not (validProof prem_lst succedent) then 
                    invalid_classical_failed <- invalid_classical_failed + 1
                else
                    match iterativeDeepeningWithProof intuitionistic_max_depth proof_refs succedent with
                    | Some proof -> 
                        check false (pred_fun_arities, antecedents, succedent, proof)
                        intuitionistic <- intuitionistic + 1
                    | None -> 
                        match iterativeDeepeningWithProofClassical classical_max_depth proof_refs succedent with
                        | Some proof ->
                            check true (pred_fun_arities, antecedents, succedent, proof)
                            classical <- classical + 1 
                        | None -> valid_classical_failed <- valid_classical_failed + 1
            // match proof_opt with
            // | Some proof ->
            // | None ->
            // try
            //     let proof =
            //         match iterativeDeepeningWithProof intial_depth proof_refs succedent with
            //         | Some (_, proof) -> proof
            //         | None -> failwith "Did not manage to prove it intuitionistically!"
            //     let checked_proof = check false (pred_fun_arities, antecedents, succedent, proof)
            //     if checked_proof = () then
            //         intuitionistic <- intuitionistic + 1
            // with
            // | _ ->
            //     if validProof prem_lst succedent then
            //         try
            //             let proof =
            //                 match iterativeDeepeningWithProof intial_depth proof_refs succedent with
            //                 | Some (_, proof) -> proof
            //                 | None -> failwith "Did not manage to prove it intuitionistically!"
            //             let checked_proof = check false (pred_fun_arities, antecedents, succedent, proof)
            //             if checked_proof = () then
            //                 intuitionistic <- intuitionistic + 1
            //         with
            //         try
            //             let proof = iterativeDeepeningWithProofClassical classical_max_depth proof_refs succedent
            //             let checked_proof = check true (pred_fun_arities, antecedents, succedent, proof)
            //             if checked_proof = () then
            //                 classical <- classical + 1
            //         with
            //         | _ ->
            //             failwithf "Classic proof search failed for sequent: %s" (ppSequent antecedents succedent)
            //             // valid_classical_failed <- valid_classical_failed + 1
            //     else invalid_classical_failed <- invalid_classical_failed + 1
            generateAndCheckProofOfGeneratedSequentsTest (i+1) tail
        | [] ->
            proof_stopwatch.Stop()
            printf "\rTests to go: %-10d | %-12f proofs/sec" 0 last_proof_speed
            printfn "\nFinding all %d proofs took %f minutes" lst_len proof_stopwatch.Elapsed.TotalMinutes
            printfn "There were %i sequents which could be proven intuitionistically" intuitionistic
            printfn "There were %i sequents which could be only be proven classically" classical
            if valid_classical_failed > 0 then
                printfn "There were %i valid sequents which could not be be proven classically" valid_classical_failed
            printfn "There were %i invalid sequents which could not be be proven classically" invalid_classical_failed

    generateAndCheckProofOfGeneratedSequentsTest 0 lst
    
module PrintAllSimpleProofsOfAutomatedSequents

open System.Diagnostics


open InversionFocusedDerivations
open FormulaGenerator
open ProofSyntax
open ProofChecker

let proofTheStuff () =
    let stopwatch = Stopwatch.StartNew()  // Start the stopwatch
    printf "\rFinding valid sequents: %s" "Incomplete" 
    let lst = FormulaGenerator.generateAllValidPropositianalFormulas 3 [Pred ("P", []); Pred ("Q", [])]//; Pred ("R", []); Pred ("S", []);Pred ("T", []); Pred ("U", [])]
    printf "\rFinding valid sequents: %s" "Complete  "
    printfn ""
    stopwatch.Stop()  // Stop the stopwatch
    printfn "Finding valid sequents took: %A s" stopwatch.Elapsed.TotalSeconds

    let lst_len = lst.Length

    let pred_fun_arities = Map.ofList [("P", (PredType, 0));("Q", (PredType, 0))] //; ("R", (PredType, 0));("S", (PredType, 0));("T", (PredType, 0));("U", (PredType, 0))]

    let mutable intuitionistic = 0
    let mutable classical = 0

    let mutable proof_stopwatch = Stopwatch.StartNew()
    let mutable last_proof_speed = 0.0
    let max_depth = 50

    let rec generateAndCheckProofOfGeneratedSequentsTest i sequent_list = 
        match sequent_list with
        | [] ->
            proof_stopwatch.Stop()
            printf "\rTests to go: %-10d | %-12f proofs/sec" 0 last_proof_speed    
            printfn "\nThere where %i sequents which could be proven intuitionistically" intuitionistic
            printfn "There where %i sequents which could be proven classically" classical
        | head::tail ->
            if i % 10000 = 0 then
                last_proof_speed <- ((float i) / proof_stopwatch.Elapsed.TotalSeconds)

            printf "\rTests to go: %-10d | %-12f proofs/sec" (lst_len - i) last_proof_speed
            let (prem_lst, succedent) = head
            let antecedents =
                match prem_lst with
                | [] -> Map.empty
                | prem::[] -> Map.ofList [("Prem", prem)]
                | _ -> failwith "Only expected one or zero antecedents"
            let proof_refs =
                Map.toList antecedents
                |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
                |> Map.ofList
            try
                let proof =
                    match iterativeDeepeningWithProof max_depth proof_refs succedent with
                    | Some (_, proof) -> proof
                    | None -> failwith "Did not manage to prove it intuitionistically!"
                let checked_proof = check false (pred_fun_arities, antecedents, succedent, proof)
                if checked_proof = () then
                    intuitionistic <- intuitionistic + 1
            with
            | _ ->
                let proof = iterativeDeepeningWithProofClassical max_depth proof_refs succedent
                let checked_proof = check true (pred_fun_arities, antecedents, succedent, proof)
                if checked_proof = () then
                    classical <- classical + 1
            
            generateAndCheckProofOfGeneratedSequentsTest (i+1) tail

    generateAndCheckProofOfGeneratedSequentsTest 0 lst
    
    // for i = 0 to lst_len - 1 do
    //     if i % 10000 = 0 then
    //         last_proof_speed <- ((float i) / proof_stopwatch.Elapsed.TotalSeconds)

    //     printf "\rTests to go: %-10d | %-12f proofs/sec" (lst_len - i) last_proof_speed
    //     let (prem_lst, succedent) = lst[i]
    //     let antecedents =
    //         match prem_lst with
    //         | [] -> Map.empty
    //         | prem::[] -> Map.ofList [("Prem", prem)]
    //         | _ -> failwith "Only expected one or zero antecedents"
    //     let proof_refs =
    //         Map.toList antecedents
    //         |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
    //         |> Map.ofList
    //     try
    //         let proof =
    //             match iterativeDeepeningWithProof max_depth proof_refs succedent with
    //             | Some (_, proof) -> proof
    //             | None -> failwith "Did not manage to prove it intuitionistically!"
    //         let checked_proof = check false (pred_fun_arities, antecedents, succedent, proof)
    //         if checked_proof = () then
    //             intuitionistic <- intuitionistic + 1
    //         ()
    //     with
    //     | _ ->
    //         let proof = iterativeDeepeningWithProofClassical max_depth proof_refs succedent
    //         let checked_proof = check true (pred_fun_arities, antecedents, succedent, proof)
    //         if checked_proof = () then
    //             classical <- classical + 1
    //         ()
    // proof_stopwatch.Stop()
    // printf "\rTests to go: %-10d | %-7f proofs/sec" 0 last_proof_speed    
    // printfn "\nThere where %i sequents which could be proven intuitionistically" intuitionistic
    // printfn "There where %i sequents which could be proven classically" classical
  
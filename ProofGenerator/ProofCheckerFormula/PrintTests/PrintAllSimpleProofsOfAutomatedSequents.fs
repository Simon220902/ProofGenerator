module PrintAllSimpleProofsOfAutomatedSequents

open System.Diagnostics
open InversionFocusedDerivations
open FormulaGenerator
open ProofSyntax
open ProofChecker
open TruthTable
open FSharp.Collections.ParallelSeq
open System.Threading
open BoxProofSyntax

type testCount = Intuitionistic | Classical | Valid_classical_failed | Invalid_classical_failed
let formula_depth = 3
let number_of_predicates = 2
let predicate_names = [ for c in 'A' .. 'Z' -> string c ][.. number_of_predicates-1]
let predicates = List.map (fun name -> Pred (name, [])) predicate_names
let pred_fun_arities = List.map (fun name -> (name, (PredType, 0))) predicate_names |> Map.ofList
//let intial_depth = 30
let intuitionistic_max_depth = 30
let classical_max_depth = 30
let testSequent premise succedent =
    let prem_lst = [premise]
    let antecedents = Map.ofList [("Prem", premise)]
    let proof_refs =
        Map.toList antecedents
        |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
        |> Map.ofList

    // match iterativeDeepeningWithProof intial_depth proof_refs succedent with
    // | Some proof -> 
    //     // printfn "trying to prove %s \n%s" (ppSequent antecedents succedent) (makeBoxProof (pred_fun_arities,antecedents,succedent,proof) |> ppBoxProof)
    //     check false (pred_fun_arities, antecedents, succedent, proof)
    //     Intuitionistic
    // | None -> 
    if not (validProof prem_lst succedent) then 
        Invalid_classical_failed
    else
        match iterativeDeepeningWithProof intuitionistic_max_depth proof_refs succedent with
        | Some proof -> 
            check false (pred_fun_arities, antecedents, succedent, proof)
            Intuitionistic
        | None -> 
            match iterativeDeepeningWithProofClassical classical_max_depth proof_refs succedent with
            | Some proof ->
                check true (pred_fun_arities, antecedents, succedent, proof)
                Classical
            | None -> Valid_classical_failed

let getShuffledFormulas () : Formula List * Formula List * Formula List  =
    let shuffle lst =
        let rng = System.Random(2)
        let arr = lst |> List.toArray
        let len = lst.Length
        for i = 0 to len - 1 do
            let index = rng.Next(len)
            let temp = arr.[i]
            arr.[i] <- arr.[index]
            arr.[index] <- temp
        arr |> Array.toList

    let formulas = generateAllFormulas formula_depth predicates
    (formulas, shuffle formulas, shuffle formulas)

let progressPrinter test_to_go sec_remaining =
    let minute_string =
        if sec_remaining >= 60 then sprintf "%i min" (sec_remaining / 60)
        else sprintf "%i sec" sec_remaining
    printf "\rTests to go: %-8d | Estimated time remaining %s " test_to_go minute_string

let printEndingText intuitionistic classical valid_classical_failed invalid_classical_failed sequent_num total_time =
    printfn "\rTests to go: %-8d | Estimated time remaining %i sec  " 0 0
    printfn "Finding all %d proofs took %f minutes" sequent_num total_time
    printfn "There were %i sequents which could be proven intuitionistically" intuitionistic
    printfn "There were %i sequents which could be only be proven classically" classical
    if valid_classical_failed > 0 then
        printfn "There were %i valid sequents which could not be be proven classically" valid_classical_failed
    printfn "There were %i invalid sequents which could not be be proven classically" invalid_classical_failed
    
let proofTheStuff () =
    printfn "\rFinding all formulas of depth %i and lower using %i or less predicates" formula_depth number_of_predicates

    let (formulas, formulas_1, formulas_2) = getShuffledFormulas () // Shuffle formula list to get better time estimate
    let formulas_len = formulas.Length
    let sequent_num = formulas_len * formulas_len
    printfn "\rFound all %i formulas of depth %i and lower with %i or less predicates" formulas_len formula_depth number_of_predicates
    let mutable intuitionistic = 0
    let mutable classical = 0
    let mutable valid_classical_failed = 0
    let mutable invalid_classical_failed = 0

    let mutable proof_stopwatch = Stopwatch.StartNew()
    let mutable latest_time = 0.0
    
    printfn "Begining proof generation for all %i sequents:" sequent_num
    List.iteri (fun i premise ->
        List.iteri (fun j succedent ->
            let index = formulas_len * i + j
            if latest_time + 0.02 < proof_stopwatch.Elapsed.TotalSeconds then
                latest_time <- proof_stopwatch.Elapsed.TotalSeconds
                let proof_per_speed = ((float index) / proof_stopwatch.Elapsed.TotalSeconds) |> int
                progressPrinter (sequent_num - index) ((sequent_num - index) / proof_per_speed)
            match testSequent premise succedent with
            | Intuitionistic           -> intuitionistic           <- intuitionistic + 1
            | Classical                -> classical                <- classical + 1 
            | Valid_classical_failed   -> valid_classical_failed   <- valid_classical_failed + 1
            | Invalid_classical_failed -> invalid_classical_failed <- invalid_classical_failed + 1
        ) formulas_2
    ) formulas_1
    proof_stopwatch.Stop()
    printEndingText intuitionistic classical valid_classical_failed invalid_classical_failed sequent_num proof_stopwatch.Elapsed.TotalMinutes

let proofTheStuffParallel () =
    printf "\rFinding all formulas of depth %i and lower using %i or less predicates" formula_depth number_of_predicates
    let (formulas, formulas_1, formulas_2) = getShuffledFormulas () // Shuffle formula list to get better time estimate
    let formulas_len = formulas.Length
    let sequent_num = formulas_len * formulas_len

    printfn "\rFound all %i formulas of depth %i and lower with %i or less predicates" formulas_len formula_depth number_of_predicates


    let intuitionistic = ref 0
    let classical = ref 0
    let valid_classical_failed = ref 0
    let invalid_classical_failed = ref 0

    let proof_stopwatch = Stopwatch.StartNew()

    printfn "Beginning proof generation for all %i sequents:" sequent_num

    let remainingTests = ref sequent_num  // Atomic counter
    let outputDone = ref false

    // Printer thread to update display
    let printerThread =
        Thread(ThreadStart(fun () ->
            while not !outputDone || !remainingTests > 0 do
                Thread.Sleep(40)  // Update every 40ms
                let currentTime = proof_stopwatch.Elapsed.TotalSeconds
                let completed = sequent_num - !remainingTests
                let proofsPerSec = System.Math.Round (float completed / currentTime) |> int
                progressPrinter !remainingTests (!remainingTests / proofsPerSec)
        ))
    printerThread.Start()

    List.iteri (fun i premise ->
        PSeq.iteri (fun j succedent ->
            Interlocked.Decrement(remainingTests) |> ignore  // Thread-safe decrement
            match testSequent premise succedent with
            | Intuitionistic           -> Interlocked.Increment intuitionistic |> ignore
            | Classical                -> Interlocked.Increment classical |> ignore
            | Valid_classical_failed   -> Interlocked.Increment valid_classical_failed |> ignore
            | Invalid_classical_failed -> Interlocked.Increment invalid_classical_failed |> ignore
        ) formulas_2
    ) formulas_1

    proof_stopwatch.Stop()
    outputDone := true  // Mark output as complete
    printerThread.Join()  // Ensure printer finishes
    printEndingText !intuitionistic !classical !valid_classical_failed !invalid_classical_failed sequent_num proof_stopwatch.Elapsed.TotalMinutes
    
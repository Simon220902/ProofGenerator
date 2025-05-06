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
open IntuitionisticCounterModels
open DrawIntuitionisticCounterModels
open System
open GeneratingAllIntuitionisticCounterModels

type testCount = Intuitionistic | Classical | Invalid
let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
let pred_fun_arities = List.map (fun name -> (name, (PredType, 0))) predicate_names |> Map.ofList
let max_depth = 1000
let testSequentMinimal premise succedent (*all_counter_models*) : testCount * int * int = 
    let prem_lst = [premise]
    let antecedents = Map.ofList [("Prem", premise)]
    // FOR INTUITIONISTIC COUNTER MODELS
    let premise' = replaceNegationWithImplicationBot premise
    let succedent' = replaceNegationWithImplicationBot succedent
    let gamma = [premise']
    let delta = [succedent']

    let proof_refs =
        Map.toList antecedents
        |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
        |> Map.ofList
    if not (validProof prem_lst succedent) then
        let CRIP_opt = disprove_alternative (gamma, delta)
        if Option.isNone CRIP_opt then 
            failwithf "Classically invalid: Could not find counter model for %s" (ppSequent antecedents succedent)
        let (kripkeCounterModel,world_count) = makeCounterModel' (Option.get CRIP_opt) //|> removeRedundantEmptyWorlds
        let world_tree = translateCounterModelToWorldTree kripkeCounterModel |> optimizeWorldTree
        let (world_count,kripkeCounterModel) = translateWorldTreeToCounterModel world_tree
        //let kripkeCounterModel = kripkeCounterModel |> kripkeCounterModelToTimeLines |> timeLinesToKripkeModel
        // Antecedents hold, but succedent does not in w1!
        let antecedent_forced_in_w1 = checkFormulaInModel kripkeCounterModel premise'
        let succedent_forced_in_w1 = checkFormulaInModel kripkeCounterModel succedent'
        if not (antecedent_forced_in_w1 &&  not succedent_forced_in_w1)
        then failwithf "Classically invalid: Antecedent was %b and succedent was %b in Kripke counter-model for %s" antecedent_forced_in_w1 succedent_forced_in_w1 (ppSequent antecedents succedent)
        (*let (fitting_counter_model_opt, size) = 
            Set.fold (fun (opt, len1) (len2, kripke_counter_model) ->
                match opt with
                | None ->
                    let antecedent_forced_in_w1 = checkFormulaInModel kripke_counter_model premise'
                    let succedent_forced_in_w1 = checkFormulaInModel kripke_counter_model succedent'
                    if antecedent_forced_in_w1 &&  not succedent_forced_in_w1 then (Some kripke_counter_model, len2)
                    else (opt, len1)
                | _ -> (opt, len1)
            ) (None, 0) all_counter_models
        if Option.isNone fitting_counter_model_opt then 
            printfn "DOT TEXT:\n%s" (makeDotForKripkeModel kripkeCounterModel)
            failwithf "No pre-generated counter model fit for %s" (ppSequent antecedents succedent)*)
        Invalid, world_count, -1
    else
        match iterativeDeepeningWithProof max_depth proof_refs succedent with
        | Some proof -> 
            check false (pred_fun_arities, antecedents, succedent, proof)
            let proof_depth = getProofDepth proof
            Intuitionistic, -1, proof_depth
        | None ->
            let CRIP_opt = disprove_alternative (gamma, delta)
            if Option.isNone CRIP_opt then 
                failwithf "Classically valid: Could not find counter model for %s" (ppSequent antecedents succedent)
            let (kripkeCounterModel, world_count) = makeCounterModel' (Option.get CRIP_opt) //|> removeRedundantEmptyWorlds //makeCounterModel (Option.get CRIP_opt)
            let world_tree = translateCounterModelToWorldTree kripkeCounterModel |> optimizeWorldTree
            let (world_count,kripkeCounterModel) = translateWorldTreeToCounterModel world_tree
            //let kripkeCounterModel = kripkeCounterModel |> kripkeCounterModelToTimeLines |> timeLinesToKripkeModel
            // Antecedents hold, but succedent does not in w1!
            let antecedent_forced_in_w1 = checkFormulaInModel kripkeCounterModel premise //checkFormulaInWorld kripkeCounterModel premise'
            let succedent_forced_in_w1 = checkFormulaInModel kripkeCounterModel succedent //checkFormulaInWorld kripkeCounterModel succedent
            if not (antecedent_forced_in_w1 &&  not succedent_forced_in_w1)
            then failwithf "Classically valid: Antecedent was %b and succedent was %b in Kripke counter-model for %s" antecedent_forced_in_w1 succedent_forced_in_w1 (ppSequent antecedents succedent)
            (*let (fitting_counter_model_opt, size) = 
                Set.fold (fun (opt, len1) (len2, kripke_counter_model) ->
                    match opt with
                    | None ->
                        let antecedent_forced_in_w1 = checkFormulaInModel kripke_counter_model premise'
                        let succedent_forced_in_w1 = checkFormulaInModel kripke_counter_model succedent'
                        if antecedent_forced_in_w1 &&  not succedent_forced_in_w1 then (Some kripke_counter_model, len2)
                        else (opt, len1)
                    | _ -> (opt, len1)
                ) (None, 0) all_counter_models
            if Option.isNone fitting_counter_model_opt then 
                printfn "DOT TEXT:\n%s" (makeDotForKripkeModel kripkeCounterModel)
                failwithf "No pre-generated counter model fit for %s" (ppSequent antecedents succedent)*)
            match iterativeDeepeningWithProofClassical max_depth proof_refs succedent with
            | Some proof ->
                check true (pred_fun_arities, antecedents, succedent, proof)
                let proof_depth = getProofDepth proof
                Classical, world_count, proof_depth
            | None -> failwithf "Classically valid: Could not find classical proof for %s" (ppSequent antecedents succedent)

let testSequentMaximal premise succedent (*all_counter_models*) : testCount * int * int = 
    let prem_lst = [premise]
    let antecedents = Map.ofList [("Prem", premise)]
    // FOR INTUITIONISTIC COUNTER MODELS
    let premise' = replaceNegationWithImplicationBot premise
    let succedent' = replaceNegationWithImplicationBot succedent
    let gamma = [premise']
    let delta = [succedent']

    let proof_refs =
        Map.toList antecedents
        |> List.map (fun (assump_name, formula) -> (formula, Assumption assump_name))
        |> Map.ofList

    let intuitionistic_proof_opt = iterativeDeepeningWithProof max_depth proof_refs succedent
    let classical_proof_opt = iterativeDeepeningWithProofClassical max_depth proof_refs succedent
    let intuitionistic_counter_model_opt = disprove_alternative (gamma, delta) |> Option.map makeCounterModel
    let classic_counter_model = not (validProof prem_lst succedent)

    match intuitionistic_proof_opt, classical_proof_opt, classic_counter_model with
    | Some intuitionistic_proof, Some classical_proof, false -> 
        check false (pred_fun_arities, antecedents, succedent, intuitionistic_proof)
        check true (pred_fun_arities, antecedents, succedent, classical_proof)
        let proof_depth = getProofDepth intuitionistic_proof
        if Option.isNone intuitionistic_counter_model_opt then Intuitionistic, -1, proof_depth
        else failwithf "Intuitionistically Valid: Found counter model %A for %s" intuitionistic_counter_model_opt (ppSequent antecedents succedent)
    | None, Some classical_proof, false ->
        check true (pred_fun_arities, antecedents, succedent, classical_proof)
        let proof_depth = getProofDepth classical_proof
        if Option.isSome intuitionistic_counter_model_opt then
            let world_count = intuitionistic_counter_model_opt |> Option.get |> Map.count 
            Classical, world_count, proof_depth
        else failwithf "Classically valid: Could not find counter model for %s" (ppSequent antecedents succedent)
    | None, None, true ->
        if Option.isSome intuitionistic_counter_model_opt then 
            let world_count = intuitionistic_counter_model_opt |> Option.get |> Map.count 
            Invalid, world_count, -1
        else failwithf "Classically invalid: Could not find counter model for %s" (ppSequent antecedents succedent)
    | Some intuitionistic_proof, None, _ -> failwithf "Found intuitionistic proof but not classical proof for %s" (ppSequent antecedents succedent)
    | Some intuitionistic_proof, Some classical_proof, true -> failwithf "Classically invalid: But found intuitionistic and classical proof for %s" (ppSequent antecedents succedent)
    | None, Some classical_proof, true -> failwithf "Classically invalid: But found classical proof for %s" (ppSequent antecedents succedent)
    | None, None, false -> failwithf "Classically valid: Found no intuitionistic or classical proof for %s" (ppSequent antecedents succedent)
      
let getShuffledFormulas formulas test_order : Formula List * Formula List  =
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

    if test_order = 1   then (formulas,formulas)
    elif test_order = 2 then (List.rev formulas, formulas)
    else                     (shuffle formulas, shuffle formulas)// Shuffle formula list to get better time estimate

let progressPrinter (test_to_go : int64) sec_remaining =
    let minutes_remaining = sec_remaining / 60
    let hours_remaining = minutes_remaining / 60
    let days_remaining = hours_remaining / 24
    let day_string = if days_remaining > 0 then sprintf "%i days " days_remaining else ""
    let hour_string = if hours_remaining > 0 then sprintf "%2i hours " (hours_remaining - days_remaining * 24) else ""
    let minutes_string = if minutes_remaining > 0 && days_remaining = 0 then sprintf "%2i min " (minutes_remaining - hours_remaining * 60) else ""
    let seconds_string = 
        if sec_remaining < 180 then
            sprintf "%2i sec" (sec_remaining - minutes_remaining * 60)
        else ""
    let time_string = sprintf "%s%s%s%s" day_string hour_string minutes_string seconds_string
    printf "\rTests to go: %-8d | Estimated time remaining %-17s" test_to_go time_string
let printEndingText counters sequent_num total_time =
    let intuitionistic, classical, invalid, sum_intui_proof_depth, max_intui_proof_depth, sum_classic_proof_depth, max_classic_proof_depth, sum_world_count, max_world_count, max_world_count_seq = counters
    printfn "\rTests to go: %-8d | Estimated time remaining %i sec  " 0 0
    printfn "Finding all %d proofs took %f minutes" sequent_num total_time
    printfn "There were %i sequents which could be proven intuitionistically" intuitionistic
    if intuitionistic > 0 then
        printfn "The intuitionistic proofs had an average depth of %i and maximum depth of %i" (sum_intui_proof_depth / intuitionistic) max_intui_proof_depth
    printfn "There were %i sequents which could be only be proven classically" classical
    if classical > 0 then
        printfn "The classical proofs had an average depth of %i and maximum depth of %i" (sum_classic_proof_depth / classical) max_classic_proof_depth
    printfn "There were %i invalid sequents." invalid
    printfn "This means a counter model was found for %i of the sequents." (classical + invalid)
    if classical + invalid > 0 then
        let average_w_cnt = float sum_world_count / float (classical + invalid)
        printfn "The counter models had on average %.3f worlds per counter model and the largest counter model had %i worlds" average_w_cnt max_world_count
        let (premise, succedent) = Option.get max_world_count_seq
        printfn "The largest counter model was for the sequent: %s" (ppSequent (Map.ofList [("premise", premise)]) succedent)

let proofTheStuff formulas testSequent test_order (*all_counter_models*) =
    let (formulas_1, formulas_2) = getShuffledFormulas formulas test_order
    let formulas_len : int64= formulas.Length
    let sequent_num : int64 = formulas_len * formulas_len
    let mutable intuitionistic = 0
    let mutable classical = 0
    let mutable invalid = 0

    let mutable sum_intui_proof_depth = 0
    let mutable max_intui_proof_depth = 0

    let mutable sum_classic_proof_depth = 0
    let mutable max_classic_proof_depth = 0

    let mutable sum_world_count = 0
    let mutable max_world_count = 0
    let mutable max_world_count_seq = None

    let mutable proof_stopwatch = Stopwatch.StartNew()
    let mutable latest_time = 0.0
    
    printfn "Begining proof generation for all %i sequents:" sequent_num
    List.iteri (fun i premise ->
        List.iteri (fun j succedent ->
            let index : int64 = formulas_len * ((int64) i) + ((int64) j)
            if latest_time + 0.02 < proof_stopwatch.Elapsed.TotalSeconds then
                latest_time <- proof_stopwatch.Elapsed.TotalSeconds
                let proof_per_speed : int64 = ((float index) / proof_stopwatch.Elapsed.TotalSeconds) |> (int64)
                progressPrinter (sequent_num - index) ( int ((sequent_num - index) / proof_per_speed))
            match testSequent premise succedent (*all_counter_models*) with
            | Intuitionistic, _, proof_depth -> 
                sum_intui_proof_depth <- sum_intui_proof_depth + proof_depth
                if max_intui_proof_depth < proof_depth then max_intui_proof_depth <- proof_depth
                intuitionistic <- intuitionistic + 1
            | Classical, world_count, proof_depth      -> 
                sum_classic_proof_depth <- sum_classic_proof_depth + proof_depth
                if max_classic_proof_depth < proof_depth then max_classic_proof_depth <- proof_depth

                sum_world_count <- sum_world_count + world_count
                if max_world_count < world_count then 
                    max_world_count <- world_count
                    max_world_count_seq <- Some (premise, succedent)
                    printfn "\nThis sequent has %i worlds: prem=%A, succ=%A" world_count premise succedent

                classical      <- classical + 1
            | Invalid, world_count, _        -> 
                sum_world_count <- sum_world_count + world_count
                if max_world_count < world_count then 
                    max_world_count <- world_count
                    max_world_count_seq <- Some (premise, succedent)
                    printfn "\nThis sequent has %i worlds: prem=%A, succ=%A" world_count premise succedent


                invalid        <- invalid + 1
        ) formulas_2
    ) formulas_1
    proof_stopwatch.Stop()
    let counters = (intuitionistic, classical, invalid, sum_intui_proof_depth, max_intui_proof_depth, sum_classic_proof_depth, max_classic_proof_depth, sum_world_count, max_world_count, max_world_count_seq)
    printEndingText counters sequent_num proof_stopwatch.Elapsed.TotalMinutes

let proofTheStuffParallel formulas testSequent test_order (*all_counter_models*) =
    let (formulas_1, formulas_2) = getShuffledFormulas formulas test_order
    let formulas_len : int64 = formulas.Length
    let sequent_num : int64 = formulas_len * formulas_len

    let intuitionistic = ref 0
    let classical = ref 0
    let invalid = ref 0

    let sum_intui_proof_depth = ref 0
    let max_intui_proof_depth = ref 0

    let sum_classic_proof_depth = ref 0
    let max_classic_proof_depth = ref 0

    let sum_world_count = ref 0
    let max_world_count = ref 0
    let max_world_count_seq = ref None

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
                let proofsPerSec : int64 = System.Math.Round (float completed / currentTime) |> int64
                progressPrinter !remainingTests ( int (!remainingTests / proofsPerSec))
        ))
    printerThread.Start()

    List.iteri (fun i premise ->
        PSeq.iteri (fun j succedent ->
            Interlocked.Decrement(remainingTests) |> ignore  // Thread-safe decrement
            match testSequent premise succedent (*all_counter_models*) with
            | Intuitionistic, _, proof_depth -> 
                Interlocked.Add(sum_intui_proof_depth, proof_depth) |> ignore
                if !max_intui_proof_depth < proof_depth then Interlocked.Exchange(max_intui_proof_depth, proof_depth) |> ignore

                Interlocked.Increment intuitionistic |> ignore
            | Classical, world_count, proof_depth      -> 
                Interlocked.Add(sum_classic_proof_depth, proof_depth) |> ignore
                if !max_classic_proof_depth < proof_depth then Interlocked.Exchange(max_classic_proof_depth, proof_depth) |> ignore

                Interlocked.Add(sum_world_count, world_count) |> ignore
                if !max_world_count < world_count then 
                    Interlocked.Exchange(max_world_count, world_count) |> ignore
                    Interlocked.Exchange(max_world_count_seq, Some (premise, succedent)) |> ignore
                    printfn "\nThis sequent has %i worlds: prem=%A, succ=%A" world_count premise succedent


                Interlocked.Increment classical |> ignore
            | Invalid, world_count, _        ->
                Interlocked.Add(sum_world_count, world_count) |> ignore
                if !max_world_count < world_count then 
                    Interlocked.Exchange(max_world_count, world_count) |> ignore
                    Interlocked.Exchange(max_world_count_seq, Some (premise, succedent)) |> ignore
                    printfn "\nThis sequent has %i worlds: prem=%A, succ=%A" world_count premise succedent


                Interlocked.Increment invalid |> ignore
        ) formulas_2
    ) formulas_1

    proof_stopwatch.Stop()
    outputDone := true  // Mark output as complete
    printerThread.Join()  // Ensure printer finishes
    let counters = (!intuitionistic, !classical, !invalid, !sum_intui_proof_depth, !max_intui_proof_depth, !sum_classic_proof_depth, !max_classic_proof_depth, !sum_world_count, !max_world_count, !max_world_count_seq)
    printEndingText counters sequent_num proof_stopwatch.Elapsed.TotalMinutes

let proofTheStuffUI () =
    printfn "UI for selecting options.\nDefaults are given in parentheses if you want this simply press enter otherwise write the number of the option."
    printf "Do you want formulas generated based on size or depth [0=size, 1=depth](Default=depth): "
    let (by_depth_or_size, n) =
        let by_depth_or_size =
            try
                let int_inp = Console.ReadLine() |> int
                if int_inp = 0 then false
                else true
            with
                |_-> true
        let n =
            if by_depth_or_size then
                printf "Depth of formulas (Default=3): "
                try
                    Console.ReadLine() |> int
                with
                    |_-> 3
            else
                printf "Size of formulas (Default=5): "
                try
                    Console.ReadLine() |> int
                with
                    |_-> 5
        (by_depth_or_size, n)
    printf "Number of predicates (Default=2): "
    let predicates =        
        let num_preds =
            try 
                Console.ReadLine() |> int
                    
            with
                |_-> 2
                
        List.map (fun name -> Pred (name, [])) predicate_names
        |> List.take num_preds
    printf "Run in parallel? [0=no, 1=yes](Default=yes): "
    let do_in_parallel =
        try
            let int_inp = Console.ReadLine() |> int
            if int_inp <> 0 && int_inp <> 1 then 1
            else int_inp
        with
            |_-> 1
    printf "Attempt all proofs/counter models: [0=no, 1=yes] (Default=no): " 
    let testSequent =
        let maximal_or_minimal =
            try
                let int_inp = Console.ReadLine() |> int
                if int_inp <> 0 && int_inp <> 1 then 0
                else int_inp
            with
                |_-> 0
        if maximal_or_minimal = 0 then testSequentMinimal
        else testSequentMaximal
    printf "Order of sequents [0=random, 1=smallest first, 2=largest first] (Default=random): "
    let test_order =
        try
            let int_inp = Console.ReadLine() |> int
            if int_inp <> 0 && int_inp <> 1 && int_inp <> 2 then 0
            else int_inp
        with
            |_-> 0
    printfn "==================== Starting generation of proofs ===================="
    let formulas =
        if by_depth_or_size then 
            printf "\rFinding all formulas of depth %i and lower using %i or less predicates" n predicates.Length
            let formulas = generateAllFormulas n predicates
            printfn "\rFound all %i formulas of depth %i and lower with %i or less predicates" formulas.Length n predicates.Length
            formulas
        else
            printf "\rFinding all formulas of size %i and lower using %i or less predicates" n predicates.Length
            let formulas = generateAllFormulasOfSize n predicates
            printfn "\rFound all %i formulas of size %i and lower with %i or less predicates" formulas.Length n predicates.Length
            formulas
    (*let all_counter_models =
        if predicates.Length = 1 then
            let p =
                match predicates[0] with
                | Pred (pn, _) -> pn
                | _ -> failwith "First element of Predicates was not a predicate"
            //  {}(), {p}(), {}({p}()), {}({}(),{p}())
            // type WorldTree = B of Set<PredName> * Set<WorldTree>
            let ø = Set.empty
            Set.ofList  [ B (ø, ø)
                        ; B (Set.singleton p, ø)
                        ; B (ø, Set.singleton (B (Set.singleton p, ø)))
                        ; B (ø, Set.ofList [B (ø, ø); B (Set.singleton p, ø)])
                        ; B (ø, Set.ofList [B (ø, ø); B (ø, Set.singleton (B (Set.singleton p, ø)))])]
            |> Set.map translateWorldTreeToCounterModel 
        elif predicates.Length = 2 then
            let res =
                makeAllModelsOfDepthxAndLess 4 (Collections.Generic.List<string> ["A"; "B"]) 
                |> Set.map translateWorldTreeToCounterModel 
            printfn "Count is %i" res.Count
            res
        elif predicates.Length = 2 then
            let (p, q) =
                match (predicates[0], predicates[1]) with
                | (Pred (p, _), Pred (q, _)) -> (p,q)
                | _ -> failwith "Two first elements of Predicates was not a predicate"
            let ø = Set.empty
            let wø = B (ø, ø)
            let wp = B (Set.singleton p, ø)
            let wq = B (Set.singleton q, ø)
            let wpq = B (Set.ofList [p ; q], ø)
            // (*
            // Not sufficient for size 7: A ∨ ¬(⊤ ∧ ¬B) ⊢ (¬A → B) ∨ ¬A
            //     Counter model that was not in the set!
            //     digraph G {
            //         rankdir=LR;
            //         node [shape = circle];
            //         start [shape=point, style=invis];
            //         start -> 0 [label=""];
            //         4 -> 5 [label="B"];
            //         2 -> 3 [label="B"];
            //         0 -> 1 [label="B"];
            //         0 -> 4 [label="A"];
            //         0 -> 2 [label=""];
            //     }
            // A ∨ ¬(⊤ ∧ ¬B) ⊢ (¬A → B) ∨ ¬A Is equivalent to:
            // A ∨ ¬(⊤ ∧ ¬B) ⊢ (¬A → B) ∨ ¬A
            // *)
            //             // 4 | 4 :  {}() | {p}() | {q}() | {p, q}() 
            // Set.ofList  [ wø
            //             ; wp 
            //             ; wq 
            //             ; wpq // The above are necessary (They symbolize all truthtables for 2 atoms)
            //             // 5 | 9 : {}({p}()) | {}({q}()) | {}({p,q}()) |  {q}({p}()) | {p}({q}())
            //             ; B (ø, Set.singleton wp) // Necessary for 5 COUNTER: B → B ∧ ⊥ ⊢ (A → ⊥) ∨ A
            //             ; B (ø, Set.singleton wq) // Necessary for 5 COUNTER: ⊥ ∨ A → ⊥ ⊢ ¬B ∨ B
            //             ; B (ø, Set.singleton wpq) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: ¬A ∨ B → A ⊢ (A → B) → A
            //             ; B (Set.singleton q, Set.singleton wp) // Necessary for 5 COUNTER: ⊤ → B ⊢ A ∨ ¬A
            //             ; B (Set.singleton p, Set.singleton wq) // Necessary for 5 COUNTER: A ∧ ⊥ ∨ A ⊢ (B → ⊥) ∨ B
            //             // 4 | 13 : {}({}(),{p}()) | {}({}(),{q}()) | {}({}(),{p, q}()) | {}({p}(),{q}())
            //             ; B (ø, Set.ofList [wø;wp]) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: ¬B ∨ (⊤ → A) ⊢ ¬¬A ∨ ¬A
            //             ; B (ø, Set.ofList [wø;wq]) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: (⊤ → ⊤) ∧ ¬A ⊢ ¬¬B ∨ ¬B
            //             ; B (ø, Set.ofList [wø; wpq]) // Necessary for 5 COUNTER: ¬¬B → A ⊢ (B → ⊥) ∨ A
            //             ; B (ø, Set.ofList [wp;wq]) // Necessary for 5 COUNTER: ¬(B ∧ A) ⊢ ¬A ∨ ¬B
            //             // 2 | 15 : | {}({p}(),{p, q}()) | {}({q}(),{p, q}())
            //             ; B (ø, Set.ofList [wp; wpq])  // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER:  (B → ¬A) → A ⊢ ¬(B → ⊥) ∨ A
            //             ; B (ø, Set.ofList [wq; wpq])  // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: (B → ¬A) → B ⊢ B ∨ ¬¬A
            //             // 2 | 17 : | {p}({}(),{q}()) | {q}({}(),{p}())
            //             ; B (Set.singleton p, Set.ofList [wø ; wq]) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: A ∨ ¬(⊥ → B) ⊢ ¬¬B ∨ ¬B
            //             ; B (Set.singleton q, Set.ofList [wø ; wp])  // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: B ∨ ¬⊥ → B ⊢ ¬¬A ∨ ¬A
            //             // 5 | 22 : | {}({q}(), {p}({q}())) | {}({p}(),{q}({p}()) | {}({p,q}(), {p}({q}())) | {}({p,q}(),{q}({p}()) | {}({p}({q}()),{q}({p}()))
            //             ; B (ø, Set.ofList [wq; B (Set.singleton p, Set.singleton wq)]) // NOT NECESSARY FOR Size 5 // Not Necessary for size 6
            //             ; B (ø, Set.ofList [wp; B (Set.singleton q, Set.singleton wp)]) // NOT NECESSARY FOR Size 5 // Not Necessary for size 6
            //             ; B (ø, Set.ofList [wpq; B (Set.singleton p, Set.singleton wq)]) // Necessary for 5 COUNTER: ¬¬(A ∧ B) ⊢ (A → B) ∨ A)
            //             ; B (ø, Set.ofList [wpq; B (Set.singleton q, Set.singleton wp)]) // Necessary for 5 COUNTER: (B → A) → B ⊢ ¬¬A → B
            //             ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq); B (Set.singleton q, Set.singleton wp)]) // NOT NECESSARY FOR Size 5 // Not Necessary for size 6
            //             ]
            // |> Set.map translateWorldTreeToCounterModel 
            // 1 world
            Set.ofList  [ wø
                        ; wp 
                        ; wq 
                        ; wpq // The above are necessary (They symbolize all truthtables for 2 atoms)
                        // {}({p}()) | {}({p}(), {}()) | {}({q}()) | {}({q}(), {}()) |
                        ; B (ø, Set.singleton wp)
                        ; B (ø, Set.ofList [wø;wp])
                        ; B (ø, Set.singleton wq)
                        ; B (ø, Set.ofList [wø;wq])
                        // {}({p,q}()) | {}({p,q}(), {}())
                        ; B (ø, Set.singleton wpq)
                        ; B (ø, Set.ofList [wø;wpq])
                        // {p}({q}()) | {p}({q}(), {}()) | {q}({p}()) | {q}({p}(), {}()) |
                        ; B (Set.singleton p, Set.singleton wq)
                        ; B (Set.singleton p, Set.ofList [wø ; wq])
                        ; B (Set.singleton q, Set.singleton wp)
                        ; B (Set.singleton q, Set.ofList [wø ; wp])
                        // {p}({q}()) | {p}({q}(), {}()) | {q}({p}()) | {q}({p}(), {}()) |
                        ; B (Set.singleton q, Set.singleton wp)
                        ; B (Set.singleton q, Set.ofList [wø; wp])
                        ; B (Set.singleton p, Set.singleton wq)
                        ; B (Set.singleton p, Set.ofList [wø; wq])
                        // {}({p}({q}())) | {}({p}({q}(), {}())) | {}({p}({q}()), {}()) | {}({p}({q}(), {}()), {}()) |
                        // {}({q}({p}())) | {}({q}({p}(), {}())) | {}({q}({p}()), {}()) | {}({q}({p}(), {}()), {}()) |
                        ; B (ø, Set.singleton (B (Set.singleton p, Set.singleton wq)))
                        ; B (ø, Set.singleton (B (Set.singleton p, Set.ofList [wø;wq])))
                        ; B (ø, Set.ofList [wø;(B (Set.singleton p, Set.singleton wq))])
                        ; B (ø, Set.ofList [wø;(B (Set.singleton p, Set.ofList [wø;wq]))])
                        ; B (ø, Set.singleton (B (Set.singleton q, Set.singleton wp)))
                        ; B (ø, Set.singleton (B (Set.singleton q, Set.ofList [wø;wp])))
                        ; B (ø, Set.ofList [wø;(B (Set.singleton q, Set.singleton wp))])
                        ; B (ø, Set.ofList [wø;(B (Set.singleton q, Set.ofList [wø;wp]))])
                        // {}({p}(), {q}()) | {}({p}(), {q}(), {}()) |
                        ; B (ø, Set.ofList [wp;wq])
                        ; B (ø, Set.ofList [wø;wp;wq])
                        // {}({p,q}(), {p}()) | {}({p,q}(), {p}(), {}()) | {}({p,q}(), {q}()) | {}({p,q}(), {q}(), {}()) |
                        ; B (ø, Set.ofList [wpq;wp])
                        ; B (ø, Set.ofList [wø;wpq;wp])
                        ; B (ø, Set.ofList [wpq;wq])
                        ; B (ø, Set.ofList [wø;wpq;wq])
                        // {}({p}(), {q}({p}())) | {}({p}(), {q}({p}()), {}()) | {}({p}(), {q}({p}(), {}())) | {}({p}(), {q}({p}(), {}()), {}()) |
                        // {}({q}(), {p}({q}())) | {}({q}(), {p}({q}()), {}()) | {}({q}(), {p}({q}(), {}())) | {}({q}(), {p}({q}(), {}()), {}()) |
                        ; B (ø, Set.ofList [wp;B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wø;wp;B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wp;B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wø;wp;B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wq;B (Set.singleton p, Set.singleton wq)])
                        ; B (ø, Set.ofList [wø;wq;B (Set.singleton p, Set.singleton wq)])
                        ; B (ø, Set.ofList [wq;B (Set.singleton p, Set.ofList [wø;wq])])
                        ; B (ø, Set.ofList [wø;wq;B (Set.singleton p, Set.ofList [wø;wq])])
                        // {}({p,q}(),{p}({q}())) | {}({p,q}(),{p}({q}(), {}())) | {}({p,q}(),{p}({q}()), {}()) | {}({p,q}(),{p}({q}(), {}()), {}()) | 
                        // {}({q,p}(),{q}({p}())) | {}({q,p}(),{q}({p}(), {}())) | {}({q,p}(),{q}({p}()), {}()) | {}({q,p}(),{q}({p}(), {}()), {}()) | 
                        ; B (ø, Set.ofList [wpq;B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wø;wpq;B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wpq;B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wø;wpq;B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.singleton wq)])
                        ; B (ø, Set.ofList [wø;wpq;B (Set.singleton p, Set.singleton wq)])
                        ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.ofList [wø;wq])])
                        ; B (ø, Set.ofList [wø;wpq;B (Set.singleton p, Set.ofList [wø;wq])])
                        // {}({p}({q}()),{q}({p}())) | {}({p}({q}()),{q}({p}()),{}()) |
                        // {}({p}({q}(),{}()),{q}({p}())) | {}({p}({q}(),{}()),{q}({p}()),{}()) |
                        // {}({p}({q}()),{q}({p}(),{}())) | {}({p}({q}()),{q}({p}(),{}()),{}()) |
                        // {}({p}({q}(),{}()),{q}({p}(),{}())) | {}({p}({q}(),{}()),{q}({p}(),{}()),{}()) |
                        ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                        // {}({p,q}(),{p}({q}()),{q}({p}())) | {}({p,q}(),{p}({q}()),{q}({p}()),{}()) |
                        // {}({p,q}(),{p}({q}(),{}()),{q}({p}())) | {}({p,q}(),{p}({q}(),{}()),{q}({p}()),{}()) |
                        // {}({p,q}(),{p}({q}()),{q}({p}(),{}())) | {}({p,q}(),{p}({q}()),{q}({p}(),{}()),{}()) |
                        // {}({p,q}(),{p}({q}(),{}()),{q}({p}(),{}())) | {}({p,q}(),{p}({q}(),{}()),{q}({p}(),{}()),{}()) |
                        ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                        ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                        ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                        ]
            |> Set.map translateWorldTreeToCounterModel 
        else Set.empty*)

        // let pred_names = (predicates |> List.map (function Pred(name, _) -> name | _ -> failwith "Expected predicate but wasn't")) |> Set.ofList
        // makeAllModels pred_names 12
        // |> Set.map translateWorldTreeToCounterModel
    // let all_counter_models = 
        // let counter_models = makeAllKripkeModels (List.take predicates.Length predicate_names |> Set.ofList)
        //Set.iter (printfn "%A")counter_models
        // printfn "We generate %i counter models for %i predicates" (counter_models.Count) (predicates.Length)
        //printfn "%A" counter_models
        // counter_models
    if do_in_parallel = 1 then
        proofTheStuffParallel formulas testSequent test_order //all_counter_models
    else
        proofTheStuff formulas testSequent test_order //all_counter_models


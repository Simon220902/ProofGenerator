module WriteProofGenerationStatistics

open System.Diagnostics
open System.IO
open ProofSyntax
open ProofUtilityFunctions
open FormulaGenerator
open ProofNormalization
open InversionDerivation
open CNF
open TruthTable
open LICSProofConstructor
open System.Collections.Generic
open IntuitionisticCounterModels

let inversionMethod proof_refs succedent = 
    iterativeDeepeningWithProof 1000 proof_refs succedent |> ignore
    let proof_opt = iterativeDeepeningWithProof 1000 proof_refs succedent
    let proof_opt = iterativeDeepeningWithProofClassical 1000 proof_refs succedent
    let sw = Stopwatch.StartNew()
    let antecedents = proof_refs |> Map.toList |> List.map fst
    let proof_opt = iterativeDeepeningWithProof 1000 proof_refs succedent
    match proof_opt with
    | Some proof -> 
        sw.Stop()
        let time = sw.Elapsed.TotalMilliseconds
        // if time > 400 then failwithf "This sequent took %.3f millisconds to prove: %s" time (ppSequent (proof_refs |> Map.toList |> List.mapi (fun i (f, proof) -> sprintf "%i" i, f) |> Map.ofList) succedent)
        proof, time
    | None ->
        // if sw.Elapsed.TotalMilliseconds > 500 then printfn "This counter took long %s" (ppSequent (proof_refs |> Map.toList |> List.mapi (fun i (f, proof) -> sprintf "%i" i, f) |> Map.ofList) succedent)
        let proof_opt = iterativeDeepeningWithProofClassical 1000 proof_refs succedent
        sw.Stop()
        // if sw.Elapsed.TotalMilliseconds > 500 then printfn "This proof took long %s" (ppSequent (proof_refs |> Map.toList |> List.mapi (fun i (f, proof) -> sprintf "%i" i, f) |> Map.ofList) succedent)
        let time = sw.Elapsed.TotalMilliseconds
        // if time > 400 then failwithf "This sequent took %.3f millisconds to prove: %s" time (ppSequent (proof_refs |> Map.toList |> List.mapi (fun i (f, proof) -> sprintf "%i" i, f) |> Map.ofList) succedent)
        match proof_opt with
        | Some proof -> proof, time
        | None -> 
            failwith "Given invalid sequent. Found no proof."

let cnfMethod proof_refs succedent =
    constructProofCNF proof_refs succedent |> ignore
    let sw = Stopwatch.StartNew()
    let proof_opt = constructProofCNF proof_refs succedent
    sw.Stop()
    let time = sw.Elapsed.TotalMilliseconds
    match proof_opt with
    | Some proof -> proof, time
    | None -> failwith "Given invalid sequent. Found no proof."

let licsMethod proof_refs succedent =
    constructProofLICS proof_refs succedent |> ignore
    let sw = Stopwatch.StartNew()
    let proof_opt = constructProofLICS proof_refs succedent
    sw.Stop()
    let time = sw.Elapsed.TotalMilliseconds
    match proof_opt with
    | Some proof -> proof, time
    | None -> failwith "Given invalid sequent. Found no proof."
let classical_proof_methods = [("Inversion", inversionMethod); ("CNF", cnfMethod); ("LICS", licsMethod)]
let WriteStatisticsForValidSeqeunts size num_preds =
    use writer = new StreamWriter("src/generated/ProofGenerationStatistics.csv")
    writer.WriteLine("Size,Generator,Depth,NormalizedDepth,MaxDepth,TimeMs")
    let mutable data_map : Map<int * string, int64 * int64 * int64 * float * int> = Map.empty
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let pred_fun_arities = Set.empty, List.map (fun name -> (name, (None, []))) predicate_names |> Map.ofList
    let predicates = 
        List.map (fun name -> Pred (name, [])) predicate_names
        |> List.take num_preds
    let formulas = generateAllFormulasOfSize size predicates
    List.iter (fun premise ->
        List.iter (fun succedent -> 
            if validFormulaUsingTruthTable (Imp (premise, succedent)) |> Option.isNone then
                let sequent_size = getFormulaSize premise + getFormulaSize succedent
                let proof_refs = Map.ofList [(premise, Assumption "premise")]
                for method_name, proof_method in classical_proof_methods do
                    let proof, time = proof_method proof_refs succedent
                    let proof_depth = getProofDepth proof
                    let _, _, _, _, normalized_proof = normalizeProof (pred_fun_arities, Map.empty, Map.ofList ["premise", premise], succedent, proof)
                    let normalized_proof_depth = getProofDepth normalized_proof
                    match Map.tryFind (sequent_size, method_name) data_map with
                    | Some (p_dep_sum, np_dep_sum, max_p_dep, time_sum, count) ->
                        data_map <- Map.add (sequent_size, method_name) (p_dep_sum + int64 proof_depth, np_dep_sum + int64 normalized_proof_depth, max max_p_dep normalized_proof_depth, time_sum + time, count+1) data_map
                    | None ->
                        data_map <- Map.add (sequent_size, method_name) (int64 proof_depth, int64 normalized_proof_depth, normalized_proof_depth, time, 1) data_map
        ) formulas 
    ) formulas
    data_map 
    |> Map.map (fun (sequent_size, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum, count) ->
        ((float p_dep_sum) / (float count), (float np_dep_sum) / (float count), max_p_dep, time_sum / (float count))
    )
    |> Map.iter (fun (sequent_size, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum) ->
        let csvRow =
            sprintf "%d,\"%s\",%.3f,%.3f,%d,%.3f"
                sequent_size method_name p_dep_sum np_dep_sum max_p_dep time_sum
        writer.WriteLine(csvRow)
    ) 

let WriteStatisticsForValidSeqeunts_v2 size num_preds =
    use writer = new StreamWriter("src/generated/ProofGenerationStatistics_v2.csv")
    writer.WriteLine("Size,Generator,Depth,NormalizedDepth,MaxDepth,TimeMs, MaxTimeMs")
    let mutable data_map : Map<int * string, int64 * int64 * int64 * float * float * int> = Map.empty
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let pred_fun_arities =  Set.empty, List.map (fun name -> (name, (None, []))) predicate_names |> Map.ofList
    for k = 1 to size do 
        printfn "\r%i" k
        for i = 1 to 2000 do  
            let antecedent = generateRandomPropositionalFormulaOfSize k num_preds
            let proof_refs = Map.ofList [(antecedent, Assumption "premise")]
            let succedent  = generateRandomPropositionalFormulaOfSize k num_preds
            if validFormulaUsingCNF (Imp (antecedent, succedent)) |> Option.isNone then
                for method_name, proof_method in classical_proof_methods do
                    let proof, time = proof_method proof_refs succedent
                    let proof_depth = getProofDepth proof
                    let _, _, _, _, normalized_proof = normalizeProof (pred_fun_arities, Map.empty, Map.ofList ["premise", antecedent], succedent, proof)
                    let normalized_proof_depth = getProofDepth normalized_proof
                    match Map.tryFind (k*2, method_name) data_map with
                    | Some (p_dep_sum, np_dep_sum, max_p_dep, time_sum, max_time, count) ->
                        data_map <- Map.add (k*2, method_name) (p_dep_sum + int64 proof_depth, np_dep_sum + int64 normalized_proof_depth, max max_p_dep normalized_proof_depth, time_sum + time, (max max_time time), count+1) data_map
                    | None ->
                        data_map <- Map.add (k*2, method_name) (int64 proof_depth, int64 normalized_proof_depth, normalized_proof_depth, time, time, 1) data_map
    data_map 
    |> Map.map (fun (num_preds, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum, max_time, count) ->
        ((float p_dep_sum) / (float count), (float np_dep_sum) / (float count), max_p_dep, time_sum / (float count), max_time)
    )
    |> Map.iter (fun (num_preds, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum, max_time) ->
        let csvRow =
            sprintf "%d,\"%s\",%.3f,%.3f,%d,%.3f,%.3f"
                num_preds method_name p_dep_sum np_dep_sum max_p_dep time_sum max_time
        writer.WriteLine(csvRow)
    ) 


let WriteStatisticsForValidSeqeunts2 size num_preds =
    use writer = new StreamWriter("src/generated/ProofGenerationStatistics2.csv")
    writer.WriteLine("NumPreds,Generator,Depth,NormalizedDepth,MaxDepth,TimeMs")
    let mutable data_map : Map<int * string, int64 * int64 * int64 * float * int> = Map.empty
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let pred_fun_arities = Set.empty, List.map (fun name -> (name, (None, []))) predicate_names |> Map.ofList
    for k = 1 to num_preds do 
        for i = 1 to 1000 do  
            let antecedent = generateRandomPropositionalFormulaOfSize size k
            let proof_refs = Map.ofList [(antecedent, Assumption "premise")]
            let succedent  = generateRandomPropositionalFormulaOfSize size k
            let num_preds = Set.union (getPreds antecedent) (getPreds succedent) |> Set.count
            if validFormulaUsingCNF (Imp (antecedent, succedent)) |> Option.isNone then
                for method_name, proof_method in classical_proof_methods do
                    let proof, time = proof_method proof_refs succedent
                    let proof_depth = getProofDepth proof
                    let _, _, _, _, normalized_proof = normalizeProof (pred_fun_arities, Map.empty, Map.ofList ["premise", antecedent], succedent, proof)
                    let normalized_proof_depth = getProofDepth normalized_proof
                    match Map.tryFind (num_preds, method_name) data_map with
                    | Some (p_dep_sum, np_dep_sum, max_p_dep, time_sum, count) ->
                        data_map <- Map.add (num_preds, method_name) (p_dep_sum + int64 proof_depth, np_dep_sum + int64 normalized_proof_depth, max max_p_dep normalized_proof_depth, time_sum + time, count+1) data_map
                    | None ->
                        data_map <- Map.add (num_preds, method_name) (int64 proof_depth, int64 normalized_proof_depth, normalized_proof_depth, time, 1) data_map
    data_map 
    |> Map.map (fun (num_preds, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum, count) ->
        ((float p_dep_sum) / (float count), (float np_dep_sum) / (float count), max_p_dep, time_sum / (float count))
    )
    |> Map.iter (fun (num_preds, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum) ->
        let csvRow =
            sprintf "%d,\"%s\",%.3f,%.3f,%d,%.3f"
                num_preds method_name p_dep_sum np_dep_sum max_p_dep time_sum
        writer.WriteLine(csvRow)
    ) 

let WriteStatisticsForValidSeqeunts2_v2 size num_preds =
    use writer = new StreamWriter("src/generated/ProofGenerationStatistics2_v2.csv")
    writer.WriteLine("NumPreds,Generator,Depth,NormalizedDepth,MaxDepth,TimeMs, MaxTimeMs")
    let mutable data_map : Map<int * string, int64 * int64 * int64 * float * float * int> = Map.empty
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let pred_fun_arities = Set.empty, List.map (fun name -> (name, (None, []))) predicate_names |> Map.ofList
    for k = 1 to num_preds do 
        for i = 1 to 10000 do  
            let antecedent, succedent, num_preds =
                let mutable antecedent = generateRandomPropositionalFormulaOfSize size (k + 1)
                let mutable succedent  = generateRandomPropositionalFormulaOfSize size (k + 1)
                let mutable num_preds_cur : int = Set.union (getPreds antecedent) (getPreds succedent) |> Set.count
                let mutable isvalid = validFormulaUsingTruthTable (Imp (antecedent, succedent)) |> Option.isNone
                let mutable count = 0
                while num_preds_cur <> k || not isvalid do
                    antecedent <- generateRandomPropositionalFormulaOfSize size (k + 1)
                    succedent  <- generateRandomPropositionalFormulaOfSize size (k + 1)
                    num_preds_cur <- Set.union (getPreds antecedent) (getPreds succedent) |> Set.count
                    isvalid <- validFormulaUsingTruthTable (Imp (antecedent, succedent)) |> Option.isNone
                    if count > 10 then printf "\rin whileloop num_preds = %i" num_preds_cur
                    count <- count + 1
                (antecedent, succedent, num_preds_cur)
            let proof_refs = Map.ofList [(antecedent, Assumption "premise")]
            for method_name, proof_method in classical_proof_methods do
                printf "\r                                  " 
                printf "\rk = %i, i = %i, %s" k i method_name
                let proof, time = proof_method proof_refs succedent
                let proof_depth = getProofDepth proof
                let _, _, _, _, normalized_proof = normalizeProof (pred_fun_arities, Map.empty, Map.ofList ["premise", antecedent], succedent, proof)
                let normalized_proof_depth = getProofDepth normalized_proof
                match Map.tryFind (num_preds, method_name) data_map with
                | Some (p_dep_sum, np_dep_sum, max_p_dep, time_sum, max_time, count) ->
                    data_map <- Map.add (num_preds, method_name) (p_dep_sum + int64 proof_depth, np_dep_sum + int64 normalized_proof_depth, max max_p_dep normalized_proof_depth, time_sum + time, (max max_time time), count+1) data_map
                | None ->
                    data_map <- Map.add (num_preds, method_name) (int64 proof_depth, int64 normalized_proof_depth, normalized_proof_depth, time, time, 1) data_map
    data_map 
    |> Map.map (fun (num_preds, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum, max_time, count) ->
        ((float p_dep_sum) / (float count), (float np_dep_sum) / (float count), max_p_dep, time_sum / (float count), max_time)
    )
    |> Map.iter (fun (num_preds, method_name) (p_dep_sum, np_dep_sum, max_p_dep, time_sum, max_time) ->
        let csvRow =
            sprintf "%d,\"%s\",%.3f,%.3f,%d,%.3f,%.3f"
                num_preds method_name p_dep_sum np_dep_sum max_p_dep time_sum max_time
        writer.WriteLine(csvRow)
    ) 


let WriteCounterModelsStatistics size num_preds = 
    use writer = new StreamWriter("src/generated/ProofGenerationStatistics3.csv")
    writer.WriteLine("Size,AvgWorldCount,MaxWorldCount,TimeMsSucces, TimeMsFailure")
    let mutable data_map : Map<int, int64 * int64 * float * int * float * int> = Map.empty
    for i = 1 to 100 do
        let premise = generateRandomPropositionalFormulaOfSize size num_preds
        let succedent = generateRandomPropositionalFormulaOfSize size num_preds
        disprove ([premise], [succedent]) |> ignore
   
    for j = 1 to size do
        for i = 1 to 50000 do
            let premise = generateRandomPropositionalFormulaOfSize j num_preds
            let succedent = generateRandomPropositionalFormulaOfSize j num_preds
            printf "\rj = %i, i=%i" j i //(ppFormula premise) (ppFormula succedent)
            let sequent_size = j*2
            disprove ([premise], [succedent]) |> ignore
            let sw = Stopwatch.StartNew()
            match disprove ([premise], [succedent]) with
            | Some crip ->
                let (kripkeCounterModel, world_count) = makeCounterModel crip
                sw.Stop()
                let time = sw.Elapsed.TotalMilliseconds
                match Map.tryFind sequent_size data_map with
                | Some (world_cnt_sum, max_world_cnt, time_sum1, count1, time_sum2, count2) ->
                    data_map <- Map.add sequent_size (world_cnt_sum + int64 world_count, max max_world_cnt (int64 world_count), time_sum1 + time, count1 + 1, time_sum2, count2) data_map
                | None ->   
                    data_map <- Map.add sequent_size (world_count, world_count, time, 1, 0.0, 0) data_map    
            | None -> 
                sw.Stop()
                let time = sw.Elapsed.TotalMilliseconds
                match Map.tryFind sequent_size data_map with
                | Some (world_cnt_sum, max_world_cnt, time_sum1, count1, time_sum2, count2) ->
                    data_map <- Map.add sequent_size (world_cnt_sum, max_world_cnt, time_sum1, count1, time_sum2 + time, count2 + 1) data_map
                | None ->   
                    data_map <- Map.add sequent_size (0, 0, 0.0, 0, time, 1) data_map

    data_map 
    |> Map.map (fun sequent_size (p_dep_sum, max_p_dep, time_sum1, count1, time_sum2, count2) ->
        (if count1 = 0 then 0.0 else float p_dep_sum / float count1), max_p_dep, (if count1 = 0 then 0.0 else time_sum1 / (float count1)), (if count2 = 0 then 0.0 else time_sum2 / (float count2))
    )
    |> Map.iter (fun sequent_size (p_dep_sum, max_p_dep, time_sum1, time_sum2) ->
        let csvRow =
            sprintf "%d,%.6f,%d,%.6f,%.6f"
                sequent_size p_dep_sum max_p_dep time_sum1 time_sum2
        writer.WriteLine(csvRow)
    )

let WriteCounterModelsStatistics2 size num_preds = 
    use writer = new StreamWriter("src/generated/ProofGenerationStatistics4.csv")
    writer.WriteLine("NumPreds,AvgWorldCount,MaxWorldCount,TimeMsSuccess,TimeMsFailure")
    let mutable data_map : Map<int, int64 * int64 * float * int * float * int> = Map.empty
    for i = 1 to 100 do
        let premise = generateRandomPropositionalFormulaOfSize size num_preds
        let succedent = generateRandomPropositionalFormulaOfSize size num_preds
        disprove ([premise], [succedent]) |> ignore
   
    for j = 1 to num_preds do
        for i = 1 to 10000 do
            let premise, succedent, num_preds =
                let mutable antecedent = generateRandomPropositionalFormulaOfSize size (j + 1)
                let mutable succedent  = generateRandomPropositionalFormulaOfSize size (j + 1)
                let mutable num_preds_cur : int = Set.union (getPreds antecedent) (getPreds succedent) |> Set.count
                let mutable isvalid = validFormulaUsingTruthTable (Imp (antecedent, succedent)) |> Option.isNone
                let mutable count = 0
                while num_preds_cur <> j || isvalid do
                    antecedent <- generateRandomPropositionalFormulaOfSize size (j + 1)
                    succedent  <- generateRandomPropositionalFormulaOfSize size (j + 1)
                    num_preds_cur <- Set.union (getPreds antecedent) (getPreds succedent) |> Set.count
                    isvalid <- validFormulaUsingTruthTable (Imp (antecedent, succedent)) |> Option.isNone
                    if count > 1000 then printf "\rin whileloop num_preds = %i" num_preds_cur
                    count <- count + 1
                (antecedent, succedent, num_preds_cur)
            printf "\r                                    "
            printf "\rj=%i, i=%i" j i
            let sw = Stopwatch.StartNew()
            match disprove ([premise], [succedent]) with
            | Some crip ->
                let (kripkeCounterModel, world_count) = makeCounterModel crip
                sw.Stop()
                let time = sw.Elapsed.TotalMilliseconds
                match Map.tryFind num_preds data_map with
                | Some (world_cnt_sum, max_world_cnt, time_sum1, count1, time_sum2, count2) ->
                    data_map <- Map.add num_preds (world_cnt_sum + int64 world_count, max max_world_cnt (int64 world_count), time_sum1 + time, count1 + 1, time_sum2, count2) data_map
                | None ->   
                    data_map <- Map.add num_preds (world_count, world_count, time, 1, 0.0, 0) data_map    
            | None -> 
                sw.Stop()
                let time = sw.Elapsed.TotalMilliseconds
                match Map.tryFind num_preds data_map with
                | Some (world_cnt_sum, max_world_cnt, time_sum1, count1, time_sum2, count2) ->
                    data_map <- Map.add num_preds (world_cnt_sum, max_world_cnt, time_sum1, count1, time_sum2 + time, count2 + 1) data_map
                | None ->   
                    data_map <- Map.add num_preds (0, 0, 0.0, 0, time, 1) data_map    

    data_map 
    |> Map.map (fun sequent_size (p_dep_sum, max_p_dep, time_sum1, count1, time_sum2, count2) ->
        ((if count1<> 0 then (float p_dep_sum) / (float count1) else -1), max_p_dep, (if count1<> 0 then (float time_sum1) / (float count1) else -1), (if count1<> 0 then (float time_sum2) / (float count2) else -1))
    )
    |> Map.iter (fun sequent_size (p_dep_sum, max_p_dep, time_sum1, time_sum2) ->
        let csvRow =
            sprintf "%d,%.6f,%d,%.6f,%.6f"
                sequent_size p_dep_sum max_p_dep time_sum1 time_sum2
        writer.WriteLine(csvRow)
    )

let WriteStatisticsForValidSeqeuntsInversionTest size num_preds =
    use writer = new StreamWriter("src/generated/ProofGenerationStatisticsInversionTest.csv")
    writer.WriteLine("Size,TimeMsPrev, TimeMsNew, MaxTimeMsPrev, MaxTimeMsNew")
    let mutable data_map : Map<int, float * float * int * float * float> = Map.empty
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let pred_fun_arities = List.map (fun name -> (name, (None, []))) predicate_names |> Map.ofList
    for i = 1 to size do 
        for j = 1 to 100 do 
            printf "\r                                    "
            printf "\ri=%i, j=%i" i j
            let antecedent = generateRandomPropositionalFormulaOfSize i num_preds
            let proof_refs = Map.ofList [(antecedent, Assumption "premise")]
            let succedent  = generateRandomPropositionalFormulaOfSize i num_preds
            if validFormulaUsingTruthTable (Imp (antecedent, succedent)) |> Option.isNone then
                let _, time_prev = inversionMethod proof_refs succedent
                let sw = Stopwatch.StartNew()
                let proof_opt, crip_opt = alternativeInversionProofSearchProcedure 1000 proof_refs succedent
                if Option.isNone proof_opt then 
                    failwithf "Given invalid sequent%s. Found no proof." (ppFormula (Imp (antecedent, succedent)))
                sw.Stop()
                let time_new = sw.Elapsed.TotalMilliseconds
                match Map.tryFind (i*2) data_map with
                | Some (time_ms_prev, time_ms_new, count, max_time_ms_prev, max_time_ms_new) ->
                    data_map <- Map.add (i*2) (time_ms_prev + time_prev, time_ms_new + time_new, count + 1, max max_time_ms_prev time_prev, max max_time_ms_new time_new) data_map
                | None ->
                    data_map <- Map.add (i*2) (time_prev, time_new, 1, time_prev, time_new) data_map
    data_map 
    |> Map.map (fun size (time_ms_prev, time_ms_new, count, max_time_ms_prev, max_time_ms_new) ->
        (time_ms_prev / float count, time_ms_new / float count, max_time_ms_prev, max_time_ms_new)
    )
    |> Map.iter (fun size (time_ms_prev, time_ms_new, max_time_ms_prev, max_time_ms_new) ->
        let csvRow =
            sprintf "%d,%.5f,%.5f,%.5f,%.5f"
                size time_ms_prev time_ms_new max_time_ms_prev max_time_ms_new
        writer.WriteLine(csvRow)
    ) 

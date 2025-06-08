module WriteTimeStatisticsForCNFandTruthTable

open TruthTable
open CNF
open FormulaGenerator
open System.Diagnostics
open System.IO
open ProofUtilityFunctions

let writeTimeStatistics1 () =
    use writer = new StreamWriter("src/generated/ValidityCheckingStatistics.csv")
    writer.WriteLine("NumbPreds,cnf_time,truth_table_time")
    let mutable data_map : Map<int, float * float * int> = Map.empty
    let f = generateRandomPropositionalFormulaOfSize 30 5
    for j = 1 to 400 do
        let validity_cnf = validFormulaUsingCNF f
        let validity_truthtable = validFormulaUsingTruthTable f
        ()
    for i = 1 to 13 do
        let numb_reps = 500
        for j = 1 to numb_reps do
            let f =
                let mutable f = generateRandomPropositionalFormulaOfSize 35 (i + 1)
                let mutable num_preds_cur : int =  getPreds f |> Set.count
                while num_preds_cur <> i do
                    f <- generateRandomPropositionalFormulaOfSize 35 (i + 1)

                    num_preds_cur <- getPreds f |> Set.count
                f
            // let f = generateRandomPropositionalFormulaOfSize 35 i
            let num_preds = Set.count (getPreds f)
            let mutable validity_cnf = None
            let sw = Stopwatch.StartNew()
            for k = 1 to 10 do
                validity_cnf <- validFormulaUsingCNF f
            sw.Stop()
            let cnf_time = sw.Elapsed.TotalMilliseconds / 10.0
            let mutable validity_truthtable = None
            let sw = Stopwatch.StartNew()
            for k = 1 to 10 do
                validity_truthtable <- validFormulaUsingTruthTable f
            sw.Stop()
            let truth_table_time = sw.Elapsed.TotalMilliseconds / 10.0
            if Option.isNone validity_cnf <> Option.isNone validity_truthtable then
                failwith "Different validity result!!!"
            match Map.tryFind num_preds data_map with
            | Some (f1, f2, count) ->
                data_map <- Map.add num_preds (f1 + cnf_time, f2 + truth_table_time, count + 1) data_map
            | None ->
                data_map <- Map.add num_preds (cnf_time, truth_table_time, 1) data_map
    data_map 
    |> Map.iter (fun num_preds (cnf_time, truth_table_time, count) ->
        let csvRow =
            sprintf "%d,%.6f,%.6f"
                num_preds (cnf_time / float count) (truth_table_time / float count)
        writer.WriteLine(csvRow)
    ) 

let writeTimeStatistics2 () =
    use writer = new StreamWriter("src/generated/ValidityCheckingStatistics2.csv")
    writer.WriteLine("NumbPreds,cnf_time,truth_table_time")
    let mutable data_map : Map<int, float * float> = Map.empty
    let f = generateRandomPropositionalFormulaOfSize 30 5
    for j = 1 to 400 do
        let validity_cnf = validFormulaUsingCNF f
        let validity_truthtable = validFormulaUsingTruthTable f
        ()
    for i = 1 to 100 do
        let numb_reps = 1000
        for j = 1 to numb_reps do
            let f = generateRandomPropositionalFormulaOfSize i 5
            let mutable validity_cnf = None
            let sw = Stopwatch.StartNew()
            for k = 1 to 10 do
                validity_cnf <- validFormulaUsingCNF f
            sw.Stop()
            let cnf_time = sw.Elapsed.TotalMilliseconds / 10.0
            let mutable validity_truthtable = None
            let sw = Stopwatch.StartNew()
            for k = 1 to 10 do
                validity_truthtable <- validFormulaUsingTruthTable f
            sw.Stop()
            let truth_table_time = sw.Elapsed.TotalMilliseconds / 10.0
            if Option.isNone validity_cnf <> Option.isNone validity_truthtable then
                failwith "Different validity result!!!"
            match Map.tryFind i data_map with
            | Some (f1, f2) ->
                data_map <- Map.add i (f1 + cnf_time, f2 + truth_table_time) data_map
            | None ->
                data_map <- Map.add i (cnf_time, truth_table_time) data_map
        let f1, f2 = Map.find i data_map
        data_map <- Map.add i (f1 / (float numb_reps), f2 / (float numb_reps)) data_map
    data_map 
    |> Map.iter (fun num_preds (cnf_time, truth_table_time) ->
        let csvRow =
            sprintf "%d,%.6f,%.6f"
                num_preds cnf_time truth_table_time
        writer.WriteLine(csvRow)
    ) 
module WriteProofGenerationStatistics

open System
open System.Diagnostics
open System.IO
open ProofSyntax
open FormulaGenerator
open ProofNormalization
open InversionDerivation
open CNF
open TruthTable

let rec getFormulaSize f =
    match f with
    | Top | Bot | Pred _ | Eq _ -> 1
    | Neg f
    | All (_, f)
    | Exi (_, f) ->
      getFormulaSize f + 1
    | Con (f1, f2)
    | Dis (f1, f2)
    | Imp (f1, f2) ->
        getFormulaSize f2 + getFormulaSize f1 + 1

let inversionMethod proof_refs succedent = 
    iterativeDeepeningWithProof 1000 proof_refs succedent |> ignore
    let sw = Stopwatch.StartNew()
    let proof_opt = iterativeDeepeningWithProof 1000 proof_refs succedent
    sw.Stop()
    let time = sw.Elapsed.TotalMilliseconds
    match proof_opt with
    | Some proof -> proof, time
    | None ->
        let sw = Stopwatch.StartNew()
        let proof_opt = iterativeDeepeningWithProofClassical 1000 proof_refs succedent
        sw.Stop()
        let time = sw.Elapsed.TotalMilliseconds
        match proof_opt with
        | Some proof -> proof, time
        | None -> failwith "Given invalid sequent. Found no proof."

let cnfMethod proof_refs succedent =
    CNFSequentProver proof_refs succedent |> ignore
    let sw = Stopwatch.StartNew()
    let proof_opt = CNFSequentProver proof_refs succedent
    sw.Stop()
    let time = sw.Elapsed.TotalMilliseconds
    match proof_opt with
    | Some proof -> proof, time
    | None -> failwith "Given invalid sequent. Found no proof."

let classical_proof_methods = [("Inversion", inversionMethod); ("CNF", cnfMethod)]
let WriteStatisticsForValidSeqeunts size num_preds =
    use writer = new StreamWriter("generated/ProofGenerationStatistics.csv")
    writer.WriteLine("Generator,Size,TimeMs,Depth,NormalizedDepth")
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let pred_fun_arities = List.map (fun name -> (name, (PredType, 0))) predicate_names |> Map.ofList

    let predicates = 
        List.map (fun name -> Pred (name, [])) predicate_names
        |> List.take num_preds
    let formulas = generateAllFormulasOfSize size predicates
    List.iter (fun premise ->
        List.iter (fun succedent -> 
            if validFormula (Imp (premise, succedent)) |> fst then
                let sequent_size = getFormulaSize premise + getFormulaSize succedent
                let proof_refs = Map.ofList [(premise, Assumption "premise")]
                for method_name, proof_method in classical_proof_methods do
                    let proof, time = proof_method proof_refs succedent
                    let proof_depth = getProofDepth proof
                    let _, _, _, normalized_proof = normalizeProof (pred_fun_arities, Map.ofList ["premise", premise], succedent, proof)
                    let normalized_proof_depth = getProofDepth normalized_proof
                    let csvRow =
                        sprintf "\"%s\",%d,%.3f,%d,%d"
                            method_name sequent_size time proof_depth normalized_proof_depth
                    writer.WriteLine(csvRow)
        ) formulas 
    )formulas
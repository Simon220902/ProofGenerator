module TruthTable

open ProofSyntax
open ConsoleTables

type TruthTable = Formula * (Map<Formula, bool> * bool) list
let rec getPreds (formula : Formula) : Formula list = 
    match formula with
    | Pred _ -> [formula]
    | Con (f1, f2) | Dis (f1, f2) | Imp (f1, f2) -> getPreds f1 @ getPreds f2
    | Neg f -> getPreds f
    | Bot | Top -> []
    | _ -> failwithf "getVars only expects propositional formulas but got %s" (ppFormula formula)

let rec evalFormula (pred_assign_map : Map<Formula, bool>) formula =
    let eval f = evalFormula pred_assign_map f
    match formula with
    | Pred _ -> Map.find formula pred_assign_map
    | Con (f1, f2) -> (eval f1) && (eval f2)
    | Dis (f1, f2) -> (eval f1) || (eval f2)
    | Imp (f1, f2) -> (not (eval f1)) || (eval f2)
    | Neg f -> not (eval f)
    | Bot -> false
    | Top -> true
    | _ -> failwithf "evalFormula only expects propositional formulas but got %s" (ppFormula formula)

let getTruthTable formula : TruthTable = 
    let preds = getPreds formula |> List.distinct
    let rec generatePredAssigments fs = 
        match fs with
        | [] -> [Map.empty]
        | f::rst -> 
            let rst_assignments = generatePredAssigments rst
            List.collect (fun m -> [ Map.add f true m; Map.add f false m ]) rst_assignments
    let pred_assignments = generatePredAssigments preds
    (formula, List.map (fun m -> (m, evalFormula m formula)) pred_assignments)

let ppTruthTable (truth_table : TruthTable) : string =
    let formula = fst truth_table
    let formula_string = ppFormula formula
    let padding = String.replicate ((formula_string.Length - 1) / 2) " "
    let preds = getPreds formula |> List.distinct
    let formulas = (preds |> List.map ppFormula) @ [formula_string] |> List.toArray
    let table = new ConsoleTable(formulas)
    for assignments, result in snd truth_table do
        let row = List.map (fun v -> if Map.find v assignments then "T" else "F") preds
        let rowWithResult = row @ [padding + if result then "T" else "F" + padding]
        table.AddRow(rowWithResult |> Seq.cast<obj> |> Seq.toArray) |> ignore
    table.ToMinimalString()

let validTruthTable (truth_table : TruthTable) : bool = 
    List.fold (fun acc (_, b) -> acc && b) true (snd truth_table)

let validFormula (formula : Formula) : bool = getTruthTable formula |> validTruthTable

let validFormula_v2 (formula : Formula) : bool =
    let atoms = getPreds formula |> List.mapi (fun i a -> a, i)
    let len = atoms.Length
    let accumulator = if len = 0 then evalFormula Map.empty formula else true
    List.fold (fun acc i  ->
        if acc then
            let map = List.map (fun (atom, p) -> atom, not (2<<<p &&& i = 0)) atoms |> Map.ofList
            evalFormula map formula
        else acc
    ) accumulator (List.init (2<<<len) id)

let validProof antecedents succedent =
    let rec leftSide (antecedents : Formula List) : Formula option = 
        match antecedents with
        | [] -> None
        | f1::rst -> 
            match leftSide rst with
            | Some f2 -> Some (Con(f1, f2))
            | None -> Some f1
    let formula =
        match leftSide antecedents with
        | Some left_side -> Imp (left_side, succedent)
        | None -> succedent
    // validFormula_v2 formula
    let truth_table = getTruthTable formula
    validTruthTable truth_table

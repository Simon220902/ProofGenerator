module TruthTable

open ProofSyntax
open ConsoleTables
type ClassicCounterProof = Map<PredName, bool>

let rec getPreds (formula : Formula) : PredName Set = 
    match formula with
    | Pred (n, _) -> Set.singleton n
    | Con (f1, f2) | Dis (f1, f2) | Imp (f1, f2) -> Set.union (getPreds f1) (getPreds f2)
    | Neg f -> getPreds f
    | Bot | Top -> Set.empty
    | _ -> failwithf "getVars only expects propositional formulas but got %s" (ppFormula formula)

let rec evalFormula (pred_assign_map : Map<PredName, bool>) formula : bool =
    let eval f = evalFormula pred_assign_map f
    match formula with
    | Pred (n, _) -> Map.find n pred_assign_map
    | Con (f1, f2) -> (eval f1) && (eval f2)
    | Dis (f1, f2) -> (eval f1) || (eval f2)
    | Imp (f1, f2) -> (not (eval f1)) || (eval f2)
    | Neg f -> not (eval f)
    | Bot -> false
    | Top -> true
    | _ -> failwithf "evalFormula only expects propositional formulas but got %s" (ppFormula formula)

let validFormula (formula : Formula) : Option<ClassicCounterProof> =
    let atoms = getPreds formula |> Set.toList |> List.mapi (fun i a -> a, i)
    let len = atoms.Length
    if len = 0 then 
        if evalFormula Map.empty formula then None
        else Some Map.empty 
    else
        List.fold (fun classic_counter_proof_opt i ->
            match classic_counter_proof_opt with
            | None ->
                let map = List.map (fun (atom, p) -> atom, not (1<<<p &&& i = 0)) atoms |> Map.ofList
                let bool_acc' = evalFormula map formula
                if bool_acc' then None
                else Some map
            | _ -> classic_counter_proof_opt
        ) None (List.init (1<<<len) id)

let equivalentFormulas (f1 : Formula) (f2 : Formula) : Option<ClassicCounterProof> =
    let atoms = Set.union (getPreds f1) (getPreds f2) |> Set.toList |> List.mapi (fun i a -> a, i)
    let len = atoms.Length
    if len = 0 then 
        if evalFormula Map.empty f1 = evalFormula Map.empty f2 then None
        else Some Map.empty
    else 
        List.fold (fun classic_counter_proof_opt  i  ->
            match classic_counter_proof_opt with
            | None ->
                let map = List.map (fun (atom, p) -> atom, not (1<<<p &&& i = 0)) atoms |> Map.ofList
                let bool_acc' = evalFormula map f1 = evalFormula map f2
                if bool_acc' then None
                else Some map
            | _ -> classic_counter_proof_opt
        ) None (List.init (1<<<len) id)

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
    |> validFormula

let ppTruthTable (formula : Formula) : string =
    let formula_string = ppFormula formula
    let padding = String.replicate ((formula_string.Length - 1) / 2) " "
    let preds = getPreds formula |> Set.toList
    let atoms = getPreds formula |> Set.toList |> List.mapi (fun i a -> a, i)
    let formulas = (preds |> List.map (fun n -> Pred (n, []))|> List.map ppFormula) @ [formula_string] |> List.toArray
    let table = new ConsoleTable(formulas)
    List.iter (fun i ->
        let assignments = List.map (fun (atom : PredName, p) -> atom, not (1<<<p &&& i = 0)) atoms |> Map.ofList
        let result = evalFormula assignments formula
        let row = List.map (fun v -> if Map.find v assignments then "T" else "F") preds
        let rowWithResult = row @ [padding + if result then "T" else "F" + padding]
        table.AddRow(rowWithResult |> Seq.cast<obj> |> Seq.toArray) |> ignore
    ) (List.init (1<<<atoms.Length) id)
    table.ToMinimalString()
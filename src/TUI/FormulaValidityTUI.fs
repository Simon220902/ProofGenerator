module FormulaValidityTUI

open Spectre.Console
open TUIUtilityFunctions
open ParseFormula
open ProofSyntax
open TruthTable
open ProofUtilityFunctions
open CNF

type Either<'a,'b> = Left of 'a | Right of 'b

let getSpectreTruthTable (formula : Formula) =
    let formula_string = ppFormula formula
    let padding = String.replicate ((formula_string.Length - 1) / 2) " "
    let preds = getPreds formula |> Set.toList
    let atoms = getPreds formula |> Set.toList |> List.mapi (fun i a -> a, i)
    let formulas = (preds |> List.map (fun n -> Pred (n, []))|> List.map ppFormula) @ [formula_string] |> List.toArray
    let table = Table()
    table.AddColumns formulas |> ignore
    let mutable found_counter = false
    List.iter (fun i ->
        let assignments = List.map (fun (atom : PredName, p) -> atom, not (1<<<p &&& i = 0)) atoms |> Map.ofList
        let result = evalFormula assignments formula
        let row = 
            if result || found_counter then 
                List.map (fun v -> if Map.find v assignments then "T" else "F") preds
            else 
                found_counter <- true
                List.map (fun v -> if Map.find v assignments then "[green]T[/]" else "[red]F[/]") preds
        let rowWithResult = row @ [padding + if result then "[green]T[/]" else "[red]F[/]" + padding]
        let renderableRow : Rendering.IRenderable array =
            rowWithResult
            |> List.map (fun s -> Markup(s) :> Rendering.IRenderable)
            |> List.toArray
        table.AddRow renderableRow |> ignore
    ) (List.init (1<<<atoms.Length) id)
    table

let valid_or_counter_gen_truth_table formula : Unit =
    match validFormulaUsingTruthTable formula with
    | Some valuation ->
        AnsiConsole.MarkupLine("[red]The formula is not valid as can be seen by the following truth table:[/]")
        AnsiConsole.Write(getSpectreTruthTable formula)
        AnsiConsole.MarkupLine(ppValuationFormula valuation)
    | None ->
        AnsiConsole.MarkupLine("[green]The formula is valid as can be seen by the following truth table:[/]")
        AnsiConsole.Write(getSpectreTruthTable formula)

let valid_or_counter_gen_cnf formula : Unit =
    let findLemPredicate formula =
        let rec getPreds formula =
            match formula with
            | Top | Neg Top
            | Bot | Neg Bot -> Set.empty
            | Dis (f1, f2) -> Set.union (getPreds f1) (getPreds f2)
            | Pred (pn, []) ->  Set.singleton (pn, true)
            | Neg (Pred (pn, [])) -> Set.singleton (pn, false)
            | _ -> failwithf "This formula is not a clause %s" (ppFormula formula)
        let preds = getPreds formula
        Set.fold (fun pred_opt (pn1, b1) ->
            Set.fold (fun pred_opt (pn2, b2) ->
                match pred_opt with
                | Some _ -> pred_opt
                | None -> if pn1 = pn2 && b1 <> b2 then Some pn1 else None
            ) pred_opt preds
        ) None preds

    let markPredCNFFormula pred_name formula: string =
        let mutable marked_pred = false
        let mutable marked_neg_pred = false
        let rec mark formula =
            match formula with
            | Top -> "⊤"
            | Neg Top -> "¬⊤"
            | Bot -> "⊥"
            | Neg Bot -> "¬⊥"
            | Dis (f1, f2) ->  sprintf "%s ∨ %s" (mark f1) (mark f2)
            | Pred (pn, []) ->  
                if pn = pred_name && not marked_pred then 
                    marked_pred <- true
                    sprintf "[green]%s[/]" pn 
                else pn
            | Neg (Pred (pn, [])) -> 
                if pn = pred_name && not marked_neg_pred then 
                    marked_neg_pred <- true
                    sprintf "[green]¬%s[/]" pn 
                else pn
            | _ -> failwithf "This formula is not a clause %s" (ppFormula formula)
        mark formula
 
    let rec markTopCNFFormula formula : string =
        let mutable marked_top = false
        let rec mark formula = 
            match formula with
            | Top -> 
                if not marked_top then 
                    marked_top <- true
                    "[green]⊤[/]" 
                else "⊤"
            | Neg Top -> "¬⊤"
            | Bot -> "⊥"
            | Neg Bot ->
                if not marked_top then 
                    marked_top <- true
                    "[green]¬⊥[/]" 
                else "¬⊥"
            | Dis (f1, f2) ->  sprintf "%s ∨ %s" (mark f1) (mark f2)
            | Pred (pn, []) -> pn
            | Neg (Pred (pn, [])) -> sprintf "¬%s" pn
            | _ -> failwithf "This formula is not a clause %s" (ppFormula formula)
        mark formula

    let rec markValidityCNFFormula formula : string =
        match formula with
        | Con (f1, f2) ->
            match f1, f2 with
            | Dis _, Dis _-> sprintf "(%s) ∧ (%s)" (markValidityCNFFormula f1) (markValidityCNFFormula f2)
            | _, Dis _-> sprintf "%s ∧ (%s)" (markValidityCNFFormula f1) (markValidityCNFFormula f2)
            | Dis _, _-> sprintf "(%s) ∧ %s" (markValidityCNFFormula f1) (markValidityCNFFormula f2)
            | _ -> sprintf "%s ∧ %s" (markValidityCNFFormula f1) (markValidityCNFFormula f2)
        | _ ->
            match findLemPredicate formula with
            | Some pred -> markPredCNFFormula pred formula
            | None -> markTopCNFFormula formula
    
    let rec simplePrintClause formula : string =
        let mark = markTopCNFFormula
        match formula with
            | Top -> "⊤"
            | Neg Top -> "¬⊤"
            | Bot -> "⊥"
            | Neg Bot -> "¬⊥"
            | Dis (f1, f2) ->  sprintf "%s ∨ %s" (mark f1) (mark f2)
            | Pred (pn, []) -> pn
            | Neg (Pred (pn, [])) -> sprintf "¬%s" pn
            | _ -> failwithf "This formula is not a clause %s" (ppFormula formula)

    let rec markInvalidClause valuation formula : string =
        let mark = markInvalidClause valuation
        match formula with
        | Con (f1, f2) ->
            match f1, f2 with
            | Dis _, Dis _-> sprintf "(%s) ∧ (%s)" (mark f1) (mark f2)
            | _, Dis _-> sprintf "%s ∧ (%s)" (mark f1) (mark f2)
            | Dis _, _-> sprintf "(%s) ∧ %s" (mark f1) (mark f2)
            | _ -> sprintf "%s ∧ %s" (mark f1) (mark f2)
        | _ -> 
            if evalFormula valuation formula then simplePrintClause formula
            else sprintf "[red]%s[/]" (simplePrintClause formula)

    let formula_cnf, toCNFProver, fromCNFProver = toCNF formula
    match validFormulaUsingCNF formula_cnf with
    | Some valuation ->
        AnsiConsole.MarkupLine("[red]The formula is not valid as can be seen by the formulas CNF equivalence:[/]")
        AnsiConsole.MarkupLine(markInvalidClause valuation formula_cnf)
        AnsiConsole.MarkupLine(ppValuationFormula valuation)
    | None ->
        AnsiConsole.MarkupLine("[green]The formula is valid as can be seen by the formulas CNF equivalence:[/]")
        AnsiConsole.MarkupLine(markValidityCNFFormula formula_cnf)
    printEquivalenceProofsTUI toCNFProver fromCNFProver formula formula_cnf "CNF"

let runFormulaValidityTUISkeleton validity_counter_gen =
    let mutable keepRunning = true
    while keepRunning do
        let formula_string_opt = askWithBack "Input a formula"
        match formula_string_opt with
        | None -> keepRunning <- false
        | Some formula_string ->
            match parseFormula formula_string with
            | Some formula ->
                validity_counter_gen formula
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse formula: %s [/]" formula_string)
        printfn ""

let runFormulaValidityTUI () =
    let mutable keepRunning = true
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "Choose validity method:"
    prompt.AddChoices   
        (["Using truth tables"; 
        "Using CNF"; 
        "Back"]) |> ignore
    while keepRunning do
        match AnsiConsole.Prompt(prompt) with
        | "Using truth tables" ->
            AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" "Using truth tables")
            runFormulaValidityTUISkeleton valid_or_counter_gen_truth_table
        | "Using CNF" ->
            AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" "Using CNF")
            runFormulaValidityTUISkeleton valid_or_counter_gen_cnf
        | "Back" -> keepRunning <- false
        | choice -> ()
    ()
    //((P=>Q)/\(Q=>R))=>(P=>Q)
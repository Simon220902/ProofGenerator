module FormulaValidityTUI

open Spectre.Console
open TUIUtilityFunctions
open ParseFormula
open ProofSyntax
open TruthTable
open CNF

type Either<'a,'b> = Left of 'a | Right of 'b

let valid_or_counter_gen_truth_table formula : Either<string, string> =
    match validFormulaUsingTruthTable formula with
    | Some valuation ->
        Right (ppTruthTable formula + "\n" + ppValuation valuation)
    | None ->
        Left ("The formula is valid as can be seen by the following truth table:\n" + ppTruthTable formula)

let valid_or_counter_gen_cnf formula : Either<string, string> =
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

    let rec markPredCNFFormula pred_name formula : string =
        let mark = markPredCNFFormula pred_name
        match formula with
            | Top -> "⊤"
            | Neg Top -> "¬⊤"
            | Bot -> "⊥"
            | Neg Bot -> "¬⊥"
            | Dis (f1, f2) ->  sprintf "%s ∨ %s" (mark f1) (mark f2)
            | Pred (pn, []) ->  
                if pn = pred_name then sprintf "[green]%s[/]" pn else pn
            | Neg (Pred (pn, [])) -> 
                if pn = pred_name then sprintf "[green]¬%s[/]" pn else pn
            | _ -> failwithf "This formula is not a clause %s" (ppFormula formula)

    let rec markTopCNFFormula formula : string =
        let mark = markTopCNFFormula
        match formula with
            | Top -> "[green]⊤[/]"
            | Neg Top -> "¬⊤"
            | Bot -> "⊥"
            | Neg Bot -> "[green]¬⊥[/]"
            | Dis (f1, f2) ->  sprintf "%s ∨ %s" (mark f1) (mark f2)
            | Pred (pn, []) -> pn
            | Neg (Pred (pn, [])) -> sprintf "¬%s" pn
            | _ -> failwithf "This formula is not a clause %s" (ppFormula formula)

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

    let formula_cnf, _, _ = toCNF formula
    match validFormulaUsingCNF formula_cnf with
    | Some valuation ->
        Right (markInvalidClause valuation formula_cnf + "\n" + ppValuation valuation)
    | None ->
        Left ("The formula is valid as can be seen by the formulas CNF equivalence:\n"+ markValidityCNFFormula formula_cnf)

let runFormulaValidityTUISkeleton validity_counter_gen =
    let mutable keepRunning = true
    while keepRunning do
        let formula_string_opt = askWithBack "Input a formula"
        match formula_string_opt with
        | None -> keepRunning <- false
        | Some formula_string ->
            match parseFormula formula_string with
            | Some formula ->
                match validity_counter_gen formula with
                | Left validity_str ->
                    AnsiConsole.MarkupLine(validity_str)
                | Right counter_str->
                    if makeYesNoPrompt "The formula is not valid. Do you want a counter model?" then
                        AnsiConsole.MarkupLine(counter_str)
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse formula: %s [/]" formula_string)
    ()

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
    //((P → Q) ∧ (Q → R)) → (P → R)
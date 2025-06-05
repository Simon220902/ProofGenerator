module ProofTUI

open TUIUtilityFunctions
open Spectre.Console
open ProofSyntax
open ProofUtilityFunctions
open ProofNormalization
open ProofChecker
open BoxProofSyntax
open BoxProverPrinter
open LatexGenerator
open ParseSequent
open CNF
open InversionDerivation
open LICSProofConstructor
open TruthTable
open IntuitionisticCounterModels
open DrawIntuitionisticCounterModels


let makeYesNoPrompt s =
    let confirmation_prompt = TextPrompt<bool>(s)
    confirmation_prompt.AddChoice(true) |> ignore
    confirmation_prompt.AddChoice(false) |> ignore
    confirmation_prompt.DefaultValue(true) |> ignore
    confirmation_prompt.WithConverter(fun choice -> if choice then "y" else "n") |> ignore
    AnsiConsole.Prompt(confirmation_prompt)

let askWithBack (prompt: string) : string option =
    let input = AnsiConsole.Ask<string>($"{prompt} (or type 'back'):")
    if input.Trim().ToLower() = "back" then None else Some input

let runInversionTUI () =
    let mutable keepRunning = true
    while keepRunning do
        let sequent_string_opt = askWithBack "Input a sequent"
        match sequent_string_opt with
        | None -> keepRunning <- false
        | Some sequent_string ->
            match parseSequent sequent_string with
            | Some (antecedents, succedent) ->
                let antecedent_map = antecedents |> List.mapi (fun i f -> sprintf "premise%i" i, f) |> Map.ofList
                match isSequentPropositional antecedent_map succedent with
                | None -> 
                    AnsiConsole.MarkupLine(sprintf "[green]Sequent: %s [/]" (ppSequent antecedent_map succedent))
                    let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
                    let proof_opt, intuitionistic =
                        match iterativeDeepeningWithProof 1000 proof_refs succedent with
                        | Some proof -> Some proof, true
                        | None ->
                            match iterativeDeepeningWithProofClassical 1000 proof_refs succedent with
                            | Some proof -> Some proof, false
                            | None -> None, false
                    match proof_opt with
                    | Some proof -> 
                        let pred_fun_arities = extractPredFunAritiesFromSequent antecedent_map succedent
                        let proof_schema = (pred_fun_arities, Map.empty, antecedent_map, succedent, proof) |> normalizeProof
                        check true proof_schema |> ignore
                        let prompt = SelectionPrompt<string>()
                        prompt.Title <- "Choose format to print the proof"
                        prompt.AddChoices   
                            (["Terminal syntax"; 
                            "BoxProver syntax";
                            "Latex syntax"]) |> ignore
                        match AnsiConsole.Prompt(prompt) with
                        | "Terminal syntax" ->
                            let box_proof = makeBoxProof proof_schema
                            AnsiConsole.MarkupLine(sprintf "%s" (ppBoxProof box_proof))
                        | "BoxProver syntax" -> 
                            printfn "%s" (ppBoxProver "CNFProof" proof_schema)
                        | "Latex syntax" -> 
                            let box_proof = makeBoxProof proof_schema
                            printfn "%s" (ppLatexBoxProof box_proof)
                        | _ -> ()
                        if not intuitionistic then
                            AnsiConsole.MarkupLine(sprintf "[yellow]This could not be proven intuitionistically.[/]")
                            let countermodel_confirmation = makeYesNoPrompt "Do you want an intuitionistic counter model?"
                            if countermodel_confirmation then
                                match disprove (antecedents, [succedent]) with
                                | Some crip ->
                                    let world_tree = makeCounterModelWorldTree crip
                                    let dot_string = makeDotForWorldTree world_tree
                                    AnsiConsole.MarkupLine(sprintf "%s" (ppWorldTree world_tree))
                                    let dot_confirmation = makeYesNoPrompt "Do you want a graphviz representation(in text)?"
                                    if dot_confirmation then printfn "%s" dot_string
                                | None -> failwith "No intuitionistic counter model found!!!"
                            else ()
                    | None ->
                        AnsiConsole.MarkupLine(sprintf "[yellow]No proof found of sequent: %s [/]" (ppSequent antecedent_map succedent))
                        let countermodel_confirmation = makeYesNoPrompt "Do you want a counter model?"
                        if countermodel_confirmation then
                            let full_formula = Imp (List.fold (fun prev_formula formula -> Con (prev_formula, formula)) Top antecedents, succedent)
                            match validFormulaUsingTruthTable full_formula with
                            | Some valuation ->
                                let ppValuation valuation =
                                    Map.toList valuation
                                    |> List.map (fun (pn, b) -> sprintf "%s = %s" pn (if b then "T" else "F"))
                                    |> String.concat ", "
                                AnsiConsole.MarkupLine(sprintf "[green]A valuation disproving the sequent: %s[/]" (ppValuation valuation))
                            | None -> AnsiConsole.MarkupLine("[red]Failed to find counter model![/]")
                        else ()
                | Some string -> AnsiConsole.MarkupLine(sprintf "[red]%s[/]" string)
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse sequent: %s [/]" sequent_string)
    ()


let runClassicalTUI sequent_prover =
    let mutable keepRunning = true
    while keepRunning do
        let sequent_string_opt = askWithBack "Input a sequent"
        match sequent_string_opt with
        | None -> keepRunning <- false
        | Some sequent_string ->
            match parseSequent sequent_string with
            | Some (antecedents, succedent) ->
                let antecedent_map = antecedents |> List.mapi (fun i f -> sprintf "premise%i" i, f) |> Map.ofList
                match isSequentPropositional antecedent_map succedent with
                | None -> 
                    AnsiConsole.MarkupLine(sprintf "[green]Sequent: %s [/]" (ppSequent antecedent_map succedent))
                    let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
                    match sequent_prover proof_refs succedent with
                    | Some proof -> 
                        let pred_fun_arities = extractPredFunAritiesFromSequent antecedent_map succedent
                        let proof_schema = (pred_fun_arities, Map.empty, antecedent_map, succedent, proof) |> normalizeProof
                        check true proof_schema |> ignore
                        let prompt = SelectionPrompt<string>()
                        prompt.Title <- "Choose format to print the proof"
                        prompt.AddChoices   
                            (["Terminal syntax"; 
                            "BoxProver syntax";
                            "Latex syntax"]) |> ignore
                        match AnsiConsole.Prompt(prompt) with
                        | "Terminal syntax" ->
                            let box_proof = makeBoxProof proof_schema
                            AnsiConsole.MarkupLine(sprintf "%s" (ppBoxProof box_proof))
                        | "BoxProver syntax" -> 
                            printfn "%s" (ppBoxProver "CNFProof" proof_schema)
                        | "Latex syntax" -> 
                            let box_proof = makeBoxProof proof_schema
                            printfn "%s" (ppLatexBoxProof box_proof)
                        | _ -> ()
                    | None ->
                        AnsiConsole.MarkupLine(sprintf "[yellow]No proof found of sequent: %s [/]" (ppSequent antecedent_map succedent))
                        let countermodel_confirmation = makeYesNoPrompt "Do you want a counter model?"
                        
                        if countermodel_confirmation then
                            let full_formula = Imp (List.fold (fun prev_formula formula -> Con (prev_formula, formula)) Top antecedents, succedent)
                            match validFormulaUsingTruthTable full_formula with
                            | Some valuation ->
                                let ppValuation valuation =
                                    Map.toList valuation
                                    |> List.map (fun (pn, b) -> sprintf "%s = %s" pn (if b then "T" else "F"))
                                    |> String.concat ", "
                                AnsiConsole.MarkupLine(sprintf "[green]A valuation disproving the sequent: %s[/]" (ppValuation valuation))
                            | None -> AnsiConsole.MarkupLine("[red]Failed to find counter model![/]")
                        else ()
                | Some string -> AnsiConsole.MarkupLine(sprintf "[red]%s[/]" string)
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse sequent: %s [/]" sequent_string)
    ()

let runCNFTUI () = runClassicalTUI constructProofCNF
let runLEMTUI () = runClassicalTUI constructProofLICS

let runProofTUI () =
    let mutable keepRunning = true
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "Choose a proof method:"
    prompt.AddChoices   
        (["Inversion based"; 
        "CNF based";
        "LEM based";  
        "Back"]) |> ignore
    while keepRunning do
        match AnsiConsole.Prompt(prompt) with
        | "Inversion based" -> 
            AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" "Inversion based")
            runInversionTUI ()
        | "CNF based" -> 
            AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" "CNF based")
            runCNFTUI ()
        | "LEM based" -> 
            AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" "LEM based")
            runLEMTUI ()
        | "Back" -> keepRunning <- false
        | _ -> ()
    ()
module ResolutionTUI

open Spectre.Console
open TUIUtilityFunctions
open ProofSyntax
open Resolution
open ResolutionBasedProofGenerator
open ParseFormula
open CNF
open ProofChecker
open ParseSequent
open BoxProofSyntax
open BoxProverPrinter
open LatexGenerator

let ppResolution (resolution : List<Clause * Map<VarName, Term>>) : string =
    List.map (fun (clause, sub_map) ->
        "when " + 
        (sub_map
        |> Map.toList
        |> List.map (fun (vn, t) -> sprintf "%s is replaced with %s" vn (ppTerm t))
        |> String.concat ", ")
        + " in " + ppClause clause
    ) resolution
    |> String.concat ", "

let runResolutionFormulaValidityTUI () =
    let mutable keepRunning = true
    while keepRunning do
        let formula_string_opt = askWithBack "Input a formula"
        match formula_string_opt with
        | None -> keepRunning <- false
        | Some formula_string ->
            match parseFormula formula_string with
            | Some formula ->
                match isValid formula with
                | neg_formula_snf, Some resolution ->
                    AnsiConsole.MarkupLine "[green]The formula is valid because the formula negated is unsatisfiable.[/]"
                    AnsiConsole.MarkupLine(sprintf "[white]When negating %s and putting it in Skolem Normal Form you get %s.[/]" (ppFormula formula) (ppFormula neg_formula_snf))
                    AnsiConsole.MarkupLine(sprintf "[white]%s is unsatisfiable %s[/]" (ppFormula neg_formula_snf) (ppResolution resolution))
                | neg_formula_snf, None ->
                    AnsiConsole.MarkupLine "[red]Resolution terminated with no solution.[/]"
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse formula: %s [/]" formula_string)
        printfn ""

let runResolutionProofGenerationTUI () = 
    let mutable keepRunning = true
    while keepRunning do
        let sequent_string_opt = askWithBack "Input a sequent"
        match sequent_string_opt with
        | None -> keepRunning <- false
        | Some sequent_string ->
            match parseSequent sequent_string with
            | Some (antecedents, succedent) ->
                let antecedent_map = antecedents |> List.mapi (fun i f -> sprintf "premise%i" i, f) |> Map.ofList
                AnsiConsole.MarkupLine(sprintf "[green]Sequent: %s [/]" (ppSequent antecedent_map succedent))
                match proveFirstOrderLogicSequent antecedents succedent with   
                | Some proof_schema ->
                    let proof_schema = proof_schema |> ProofNormalization.normalizeProof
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
                        printfn "%s" (ppBoxProver "ClassicalProof" proof_schema)
                        AnsiConsole.MarkupLine("The proof can be checked and loaded using the following link:")
                        AnsiConsole.MarkupLine(sprintf "[blue link]https://boxprover.utr.dk/[/]")
                    | "Latex syntax" -> 
                        let box_proof = makeBoxProof proof_schema
                        printfn "%s" (ppLatexBoxProof box_proof)
                    | _ -> ()
                | None -> 
                    AnsiConsole.MarkupLine(sprintf "[yellow]No proof found of sequent: %s [/]" (ppSequent antecedent_map succedent))
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse sequent: %s [/]" sequent_string)
        printfn ""
    ()

let runResolutionTUI () =
    let mutable keepRunning = true
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "Formula validity or proof generation:"
    prompt.AddChoices   
        (["Formula validity"; 
        "Proof generation"; 
        "Back"]) |> ignore
    while keepRunning do
        match AnsiConsole.Prompt(prompt) with
        | "Formula validity" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Formula validity")
            runResolutionFormulaValidityTUI ()
        | "Proof generation" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Proof generation")
            runResolutionProofGenerationTUI()
        | "Back" -> keepRunning <- false
        | _ -> ()
    ()
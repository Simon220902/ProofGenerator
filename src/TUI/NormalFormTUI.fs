module NormalFormTUI

open TUIUtilityFunctions
open Spectre.Console
open ProofSyntax
open ProofUtilityFunctions
open ProofNormalization
open ProofChecker
open BoxProofSyntax
open BoxProverPrinter
open LatexGenerator
open ParseFormula
open CNF
open PNF
open Skolemization

let runSkolemNormalFormTUI () =
    let mutable keepRunning = true
    while keepRunning do
        let formula_string_opt = askWithBack "Input a formula"
        match formula_string_opt with
        | None -> keepRunning <- false
        | Some formula_string ->
            match parseFormula formula_string with
            | Some formula ->
                let formula_snf = toSNF formula
                printfn "Here is the formula in SNF:\n%s"  (ppFormula formula_snf)
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse formula: %s [/]" formula_string)
        printfn ""

let runNormalFormTUISkeleton acronym normalFormFunction =
    let mutable keepRunning = true
    while keepRunning do
        let formula_string_opt = askWithBack "Input a formula"
        match formula_string_opt with
        | None -> keepRunning <- false
        | Some formula_string ->
            match parseFormula formula_string with
            | Some formula ->
                let formula_nf, to_nf_prover, from_nf_prover = normalFormFunction formula
                AnsiConsole.MarkupLine(sprintf "[green]Here is the formula in %s:[/]\n%s" acronym (ppFormula formula_nf))
                printEquivalenceProofsTUI to_nf_prover from_nf_prover formula formula_nf acronym
            | None ->
                AnsiConsole.MarkupLine(sprintf "[red]Failed to parse formula: %s [/]" formula_string)
        printfn ""

let runNormalFormTUI () =
    let mutable keepRunning = true
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "Choose a normal form:"
    prompt.AddChoices   
        (["Implication Free (IFF)"; 
        "Negation Normal Form (NNF)";
        "Conjuctive Normal Form (CNF)";  
        "Prenex Normal Form (PNF)";
        "Prenex Conjuctive Normal Form (PCNF)";
        "Skolem Normal Form (SNF)";
        "Back"]) |> ignore
    while keepRunning do
        match AnsiConsole.Prompt(prompt)  with
        | "Implication Free (IFF)" -> 
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Implication Free (IFF)")
            runNormalFormTUISkeleton "IFF" toIFF
        | "Negation Normal Form (NNF)" -> 
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Negation Normal Form (NNF)")
            runNormalFormTUISkeleton "NNF" toNNF
        | "Conjuctive Normal Form (CNF)" -> 
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Conjuctive Normal Form (CNF)")
            runNormalFormTUISkeleton "CNF" toCNF
        | "Prenex Normal Form (PNF)" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Prenex Normal Form (PNF)")
            runNormalFormTUISkeleton "PNF" toPNF
        | "Prenex Conjuctive Normal Form (PCNF)" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Prenex Conjuctive Normal Form (PCNF)")
            runNormalFormTUISkeleton "PCNF" toPCNF
        | "Skolem Normal Form (SNF)" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Skolem Normal Form (SNF)")
            runSkolemNormalFormTUI ()
        | "Back" -> keepRunning <- false
        | _ -> ()
    ()
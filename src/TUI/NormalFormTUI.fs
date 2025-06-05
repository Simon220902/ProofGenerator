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
                printfn "Here is the formula in %s:\n%s" acronym (ppFormula formula_nf)
                if makeYesNoPrompt "Do you want a proof of equivalence?" then
                    let proof_to_nf = to_nf_prover (Assumption "Premise")
                    let proof_from_nf = from_nf_prover (Assumption "Premise")
                    let pred_fun_arities = extractPredFunArities formula
                    let parameters_to_nf = extractParametersProof (extractParametersFormula formula) proof_to_nf
                    let parameters_from_nf = extractParametersProof (extractParametersFormula formula_nf) proof_from_nf
                    let proof_schema_to   = (pred_fun_arities, parameters_to_nf, Map.ofList ["Premise", formula], formula_nf, proof_to_nf) |> normalizeProof
                    let proof_schema_from = (pred_fun_arities, parameters_from_nf, Map.ofList ["Premise", formula_nf], formula, proof_from_nf) |> normalizeProof
                    check true proof_schema_to   |> ignore
                    check true proof_schema_from |> ignore
                    let prompt = SelectionPrompt<string>()
                    prompt.Title <- "Choose format to print the proof"
                    prompt.AddChoices   
                        (["Terminal syntax"; 
                        "BoxProver syntax";
                        "Latex syntax"]) |> ignore
                    match AnsiConsole.Prompt(prompt) with
                    | "Terminal syntax" ->
                        let box_proof_to = makeBoxProof proof_schema_to
                        let box_proof_from = makeBoxProof proof_schema_from
                        AnsiConsole.MarkupLine(sprintf "[green]The proof to %s:[/]" acronym)
                        AnsiConsole.MarkupLine(sprintf "%s" (ppBoxProof box_proof_to))
                        AnsiConsole.MarkupLine(sprintf "[green]The proof from %s:[/]" acronym)
                        AnsiConsole.MarkupLine(sprintf "%s" (ppBoxProof box_proof_from))
                    | "BoxProver syntax" -> 
                        AnsiConsole.MarkupLine(sprintf "[green]The BoxProver proof to %s:[/]" acronym)
                        printfn "%s" (ppBoxProver "NormalFormProof" proof_schema_to)
                        AnsiConsole.MarkupLine(sprintf "[green]The BoxProver proof from %s:[/]" acronym)
                        printfn "%s" (ppBoxProver "NormalFormProof" proof_schema_from)
                        AnsiConsole.MarkupLine("The proofs can be checked and loaded using the following link:")
                        AnsiConsole.MarkupLine(sprintf "[blue link]https://boxprover.utr.dk/[/]")
                    | "Latex syntax" ->
                        AnsiConsole.MarkupLine(sprintf "[green]The Latex proof to %s:[/]" acronym)
                        let box_proof_to = makeBoxProof proof_schema_to
                        printfn "%s" (ppLatexBoxProof box_proof_to)
                        AnsiConsole.MarkupLine(sprintf "[green]The Latex proof to %s:[/]" acronym)
                        let box_proof_from = makeBoxProof proof_schema_from
                        printfn "%s" (ppLatexBoxProof box_proof_from)
                    | _ -> ()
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
module TUIUtilityFunctions

open Spectre.Console
open System
open BoxProofSyntax
open BoxProverPrinter
open LatexGenerator
open LambdaPrettyPrinter
open ProofSyntax
open ProofUtilityFunctions
open ProofNormalization
open ProofChecker

let continuePrompt () =
    AnsiConsole.MarkupLine("[yellow]Press [green]Enter[/] to continue...[/]")
    while Console.ReadKey(true).Key <> ConsoleKey.Enter do ()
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

let ppValuation valuation =
    Map.toList valuation
    |> List.map (fun (pn, b) -> sprintf "%s = %s" pn (if b then "[green]T[/]" else "[red]F[/]"))
    |> String.concat ", "

let ppValuationSequent valuation =
    ppValuation valuation
    |> sprintf "Here's a valuation disproving the sequent: %s"

let ppValuationFormula valuation =
    ppValuation valuation
    |> sprintf "Here's a valuation for which the formula is not valid: %s"

let chooseProofPrintMethod () =
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "Choose format to print the proof"
    prompt.AddChoices   
        (["Terminal syntax"; 
        "BoxProver syntax";
        "Latex syntax";
        "Lambda syntax"]) |> ignore
    match AnsiConsole.Prompt(prompt) with
    | "BoxProver syntax" -> 
        fun proof_schema ->
            printfn "%s" (ppBoxProver "ClassicalProof" proof_schema)
            AnsiConsole.MarkupLine("The proof can be checked and loaded using the following link:")
            AnsiConsole.MarkupLine(sprintf "[blue link]https://boxprover.utr.dk/[/]")
    | "Latex syntax" -> 
        fun proof_schema ->
            let box_proof = makeBoxProof proof_schema
            printfn "%s" (ppLatexBoxProof box_proof)
    | "Lambda syntax" ->
        fun proof_schema ->
            let pred_fun_arities, active_variables, antecedents, _, proof = proof_schema
            let introTerm = proofToIntro pred_fun_arities active_variables antecedents proof
            printfn "%s" (ppLambdaIntro introTerm)
    | _ -> //"Terminal syntax"
        fun proof_schema ->
            let box_proof = makeBoxProof proof_schema
            AnsiConsole.MarkupLine(sprintf "%s" (ppBoxProof box_proof))

let makeEquivalenceProofTUI prover f_ante f_suc =
    let pred_fun_arities = extractPredFunArities f_ante
    let proof = prover (Assumption "Premise")
    let parameters = extractParametersProof (extractParametersFormula f_ante) proof
    (pred_fun_arities, parameters, Map.ofList ["Premise", f_ante], f_suc, proof) |> normalizeProof

let printEquivalenceProofsTUI to_nf_prover from_nf_prover formula formula_nf acronym =
    if makeYesNoPrompt "Do you want a proof of equivalence?" then
        let proof_schema_to   = makeEquivalenceProofTUI to_nf_prover formula formula_nf
        let proof_schema_from = makeEquivalenceProofTUI from_nf_prover formula_nf formula
        check true proof_schema_to   |> ignore
        check true proof_schema_from |> ignore
        let proofPrintMethod = chooseProofPrintMethod ()
        AnsiConsole.MarkupLine(sprintf "[green]The proof to %s:[/]" acronym)
        proofPrintMethod proof_schema_to
        AnsiConsole.MarkupLine(sprintf "[green]The proof from %s:[/]" acronym)
        proofPrintMethod proof_schema_from
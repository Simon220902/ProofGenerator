module MainTUI

open Spectre.Console
open ProofTUI

let runCounterTUI () = ()
let runValidityTUI () = ()
let runNormalFormTUI () = ()
let runResolutionTUI () = ()

let runMainTUI () =
    let panel = Panel("[blue bold]Welcome to the Logic Toolbox![/]")
    panel.Border <- BoxBorder.Double
    AnsiConsole.Write(panel)
    let mutable keepRunning = true
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "What would you like to do?:"
    prompt.AddChoices   
        (["Prove propositional sequents"; 
        "Disprove propositional sequents";
        "Put formulas in normal form"; 
        "Check validity of propositional formulas"; 
        "Use resolution to reason about predicate logic (Work in progress)"; 
        "Exit"]) |> ignore
    while keepRunning do
        match AnsiConsole.Prompt(prompt) with
        | "Prove propositional sequents" ->
            AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" "Prove propositional sequents")
            runProofTUI ()
        | "Exit" -> keepRunning <- false
        | choice -> AnsiConsole.MarkupLine(sprintf "[green]%s selected[/]" choice)
    ()
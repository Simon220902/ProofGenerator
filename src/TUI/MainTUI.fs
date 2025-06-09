module MainTUI

open Spectre.Console
open TUIUtilityFunctions
open ProofTUI
open NormalFormTUI
open FormulaValidityTUI
open ResolutionTUI
open LICSExercisesTUI
open ATPProblemsTUI

let printGuide () =
    let panel = Panel("[bold]Guide to using these tools:[/]")
    panel.Border <- BoxBorder.Double
    AnsiConsole.Write(panel)
    AnsiConsole.MarkupLine("[underline bold]1. How to use TUI:[/]")
    AnsiConsole.MarkupLine("[grey]Select options with the Arrowkeys and confirm with Enter.\nWhen prompted to write a formula or a sequent it is also\nan option to write \"back\" in order to go backwards in the UI.[/]\n")
    continuePrompt ()
    AnsiConsole.MarkupLine("[underline bold]2.Writing formulas and sequents:[/]")
    AnsiConsole.MarkupLine("[grey]In many of the tools you will be asked to input a formula or sequent.\nWe have a parser for formulas and sequents, that expect the following input.\n\nGrammar for formulas:\n\t[/][mediumpurple]F ::= bot | top | p | p(T1, ..., Tk)\n\t    | ~ F | F /\\ F | F \\/ F | F => F\n\t    | all x. F | exi x. F | T = T | T != T[/]\n[grey]The precedence of the logical connectives are as follows from highest to lowest:[/][mediumpurple]\n\t~\n\t/\\\n\t\\/\n\t=>\n\tall, exi\n[/][grey]Where [/][mediumpurple]/\\[/] [grey]and[/] [mediumpurple]\\/[/] [grey]are left-associative and[/] [mediumpurple]=>[/] [grey]is right-associative.\nHere \"p\" is a predicate name, \"x\" is a variablename and \"T\" a term.\np and x must start with a letter or a backslash (\\) (to allow e.g. greek letters in LaTex), but can have numbers(0-9), underscores (_) and primes (') after that.\nIf p has arity 0 it can be written directly and is how one would represent propositional atoms,\nif p has artiy > 0 the terms should be enclosed in parentheses and comma-separated.\n\nA sequent is written as: [/][mediumpurple]F1, ..., Fk |- F[/]\n[grey]- F1, ..., Fk indicates that the k antecedents are written as comma-separated formulas, where k >= 0.\n- \"|-\" is the turnsile symbol separating the antecedents from the succedent.\n- F is the succedent.\n\nGrammar for terms:\n\t[/][mediumpurple]T ::= x | f(T1, ..., Tk)[/][grey]\nHere \"x\" is a variable and \"f\" a function symbol.\nIf f has arity 0 it must have an empty set of parentheses.\nThe same name restrictions apply for names of function symbols as for variables and predicate names.[/]\n[grey]For the connectives both the simple ASCII representation work as well as their prettier\nunicode counterparts i.e. [/][mediumpurple]⊤, ⊥, ¬, ∧, ∨, →, ∀, ∃, =, ≠, ⊢[/]\n")
    continuePrompt ()
    AnsiConsole.MarkupLine("[underline bold]3. How to use BoxProver proofs:[/]")
    AnsiConsole.MarkupLine("[grey]The outputted BoxProver syntax is intended for the webtool: [blue link]https://boxprover.utr.dk/[/]\nmade by Ulrik Terp Rasmussen which utilizes twelf inorder to\ncheck the correctness of proofs of predicate logic.\nThe proof we output can simply be inputted in the input window of boxprover in order to check them.[/]\n")
    continuePrompt ()
    AnsiConsole.MarkupLine("[underline bold]4. How to use latex proofs:[/]")
    AnsiConsole.MarkupLine("[grey]The LaTex proofs that we output use Paul Taylor's latex library \"boxproof\".\nYou can find the necessary documentation on [blue link]https://www.paultaylor.eu/~pt/proofs/[/],\nwhich includes the file \"boxproof.sty\" needed for the proofs.\nIf you want to use the proofs we output, the following should be included in the .tex file:[mediumpurple]\n\t\\usepackage{boxproof}\n\t{\\escapechar-1 \\xdef\\bra{\\string\\{}\\xdef\\ket{\\string\\}}}\n\t\\showboxbreadth 999\n\t\\showboxdepth 999\n\t\\tracingoutput 1\n\t\\def\\elim#1{{{#1}{\\text{E}}}}\n\t\\def\\intro#1{{{#1}{\\text{I}}}}[/]\nThe LaTex proofs we generate are intendedd for smaller proofs which can fit on one page.\nLarger proofs may exhibit strange behavior.[/]\n")
    continuePrompt ()
    AnsiConsole.MarkupLine("[underline bold]5. How to use GraphViz graphz:[/]")
    AnsiConsole.MarkupLine("[grey]The intuitionistic countermodels are output both as \"WorldTrees\" (see our report) and\ngiven as a graph in the GraphViz DOT language (See [blue link]https://graphviz.org/[/])\nThis can be rendered using a GraphViz rendering engine or for a quick copy-paste inspection using this online renderer: [blue link]https://dreampuf.github.io/GraphvizOnline/?engine=dot[/]\n[/]\n")

let runMainTUI () =
    let panel = Panel("[blue bold]Tools for Propositional and Predicate Logic\nby Rasmus Kiel & Simon Lykke Andersen[/]")
    panel.Border <- BoxBorder.Double
    AnsiConsole.Write(panel)
    let mutable keepRunning = true
    let multi_prompt = MultiSelectionPrompt<string>()
    let prompt = SelectionPrompt<string>()
    prompt.Title <- "Select a tool:"
    prompt.AddChoices   
        (["Guide";
        "Prove propositional sequents"; 
        "Formula normal-form"; 
        "Classical formula validity"; 
        "LICS exercises";
        "ATP problems";
        // "[grey]Use resolution to reason about predicate logic (Work in progress)[/]"; 
        "Exit"]) |> ignore

    while keepRunning do
        match AnsiConsole.Prompt(prompt) with
        | "Guide" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Guide")
            printGuide()
        | "Prove propositional sequents" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Prove propositional sequents")
            runProofTUI ()
        | "Formula normal-form" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]" "Formula normal-form")
            runNormalFormTUI ()
        |  "Classical formula validity" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]"  "Classical formula validity")
            runFormulaValidityTUI ()
        | "[grey]Use resolution to reason about predicate logic (Work in progress)[/]" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]"  "Use resolution to reason about predicate logic (Work in progress)")
            runResolutionTUI ()
        | "LICS exercises" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]"  "LICS exercises")
            runLICSExercisesTUI ()
        | "ATP problems" ->
            AnsiConsole.MarkupLine(sprintf "[green]You selected: %s[/]"  "ATP problems")
            runATPProblemsTUI ()
        | "Exit" -> keepRunning <- false
        | choice -> ()
    ()
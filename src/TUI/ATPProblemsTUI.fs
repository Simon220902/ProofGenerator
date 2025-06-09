module ATPProblemsTUI

open Spectre.Console
open TUIUtilityFunctions
open ProofSyntax
open ProofUtilityFunctions
open ProofChecker
open InversionDerivation
open TruthTable
open IntuitionisticCounterModels
open DrawIntuitionisticCounterModels
open ProofNormalization
open LICSProofConstructor
open CNF

let ATPProblemSolverInversion antecedents succedent =
    let antecedent_map = antecedents |> List.mapi (fun i f -> sprintf "premise%i" i, f) |> Map.ofList
    let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
    AnsiConsole.MarkupLine(sprintf "[green]Sequent: %s [/]" (ppSequent antecedent_map succedent))
    let proof_opt, intuitionistic =
        match iterativeDeepeningWithProof 1000 proof_refs succedent with
        | Some proof -> Some proof, true
        | None ->
            match iterativeDeepeningWithProofClassical 1000 proof_refs succedent with
            | Some proof -> Some proof, false
            | None -> None, false
    match proof_opt with
    | Some proof -> 
        let signature = extractSignatureFromSequent antecedent_map succedent
        let proof_schema = (signature, Map.empty, antecedent_map, succedent, proof) |> normalizeProof
        check true proof_schema |> ignore
        let proofPrintMethod = chooseProofPrintMethod ()
        proofPrintMethod proof_schema
        if not intuitionistic then
            AnsiConsole.MarkupLine(sprintf "[yellow]This could not be proven intuitionistically.[/]")
            let antecedents' = List.map replaceNegationWithImplicationBot antecedents
            let succedent' = replaceNegationWithImplicationBot succedent
            match disprove (antecedents', [succedent']) with
            | Some crip ->
                let world_tree = makeCounterModelWorldTree crip
                let dot_string = makeDotForWorldTree world_tree
                AnsiConsole.MarkupLine(sprintf "%s" (ppWorldTree world_tree))
                let dot_confirmation = makeYesNoPrompt "Do you want a graphviz representation(in text)?"
                if dot_confirmation then 
                    printfn "%s" dot_string
                    AnsiConsole.MarkupLine("The graph can be loaded using the following link:")
                    AnsiConsole.MarkupLine(sprintf "[blue link]https://dreampuf.github.io/GraphvizOnline/?engine=dot[/]")
            | None -> AnsiConsole.MarkupLine("[red]ERROR: No intuitionistic counter model was found![/]")
        else ()
    | None ->
        AnsiConsole.MarkupLine(sprintf "[yellow]No proof found of sequent: %s [/]" (ppSequent antecedent_map succedent))

        let full_formula = Imp (List.fold (fun prev_formula formula -> Con (prev_formula, formula)) Top antecedents, succedent)
        match validFormulaUsingTruthTable full_formula with
        | Some valuation ->
            AnsiConsole.MarkupLine(sprintf "%s" (ppValuationSequent valuation))
        | None -> AnsiConsole.MarkupLine("[red]Failed to find countermodel![/]")

        AnsiConsole.MarkupLine(sprintf "[yellow]This could not be proven intuitionistically.[/]")
        let antecedents' = List.map replaceNegationWithImplicationBot antecedents
        let succedent' = replaceNegationWithImplicationBot succedent
        match disprove (antecedents', [succedent']) with
        | Some crip ->
            let world_tree = makeCounterModelWorldTree crip
            let dot_string = makeDotForWorldTree world_tree
            AnsiConsole.MarkupLine(sprintf "%s" (ppWorldTree world_tree))
            let dot_confirmation = makeYesNoPrompt "Do you want a graphviz representation(in text)?"
            if dot_confirmation then 
                printfn "%s" dot_string
                AnsiConsole.MarkupLine("The graph can be loaded using the following link:")
                AnsiConsole.MarkupLine(sprintf "[blue link]https://dreampuf.github.io/GraphvizOnline/?engine=dot[/]")
        | None -> AnsiConsole.MarkupLine("[red]ERROR: No intuitionistic counter model was found![/]")

let ATPProblemSolverLICS antecedents succedent =
    let antecedent_map = antecedents |> List.mapi (fun i f -> sprintf "premise%i" i, f) |> Map.ofList
    AnsiConsole.MarkupLine(sprintf "[green]Sequent: %s [/]" (ppSequent antecedent_map succedent))
    let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
    match constructProofLICS proof_refs succedent with
    | Some proof -> 
        let signature = extractSignatureFromSequent antecedent_map succedent
        let proof_schema = (signature, Map.empty, antecedent_map, succedent, proof) |> normalizeProof
        check true proof_schema |> ignore
        let proofPrintMethod = chooseProofPrintMethod ()
        proofPrintMethod proof_schema
    | None ->
        AnsiConsole.MarkupLine(sprintf "[yellow]No proof found of sequent: %s [/]" (ppSequent antecedent_map succedent))
        let countermodel_confirmation = makeYesNoPrompt "Do you want a countermodel?"
        if countermodel_confirmation then
            let full_formula = Imp (List.fold (fun prev_formula formula -> Con (prev_formula, formula)) Top antecedents, succedent)
            match validFormulaUsingTruthTable full_formula with
            | Some valuation ->
                AnsiConsole.MarkupLine(sprintf "[green]A valuation disproving the sequent[/]: %s" (ppValuationSequent valuation))
            | None -> AnsiConsole.MarkupLine("[red]Failed to find countermodel![/]")
        else ()

let ATPProblemSolverCNF antecedents succedent =
    let antecedent_map = antecedents |> List.mapi (fun i f -> sprintf "premise%i" i, f) |> Map.ofList
    AnsiConsole.MarkupLine(sprintf "[green]Sequent: %s [/]" (ppSequent antecedent_map succedent))
    let proof_refs = antecedents |> List.mapi (fun i f -> f, Assumption (sprintf "premise%i" i)) |> Map.ofList
    match constructProofCNF proof_refs succedent with
    | Some proof -> 
        let signature = extractSignatureFromSequent antecedent_map succedent
        let proof_schema = (signature, Map.empty, antecedent_map, succedent, proof) |> normalizeProof
        check true proof_schema |> ignore
        let proofPrintMethod = chooseProofPrintMethod ()
        proofPrintMethod proof_schema
    | None ->
        AnsiConsole.MarkupLine(sprintf "[yellow]No proof found of sequent: %s [/]" (ppSequent antecedent_map succedent))
        let countermodel_confirmation = makeYesNoPrompt "Do you want a countermodel?"
        if countermodel_confirmation then
            let full_formula = Imp (List.fold (fun prev_formula formula -> Con (prev_formula, formula)) Top antecedents, succedent)
            match validFormulaUsingTruthTable full_formula with
            | Some valuation ->
                AnsiConsole.MarkupLine(sprintf "[green]A valuation disproving the sequent[/]: %s" (ppValuationSequent valuation))
            | None -> AnsiConsole.MarkupLine("[red]Failed to find countermodel![/]")
        else ()

let ATPProblemSolver = ATPProblemSolverInversion

let p = Pred ("p", [])
let q = Pred ("q", [])
let r = Pred ("r", [])
let s = Pred ("s", [])

let doubleImplication f1 f2 = Con (Imp (f1,f2), Imp (f2, f1))

let problem1 () =   
    let antecedents = []
    let succedent = Con (Imp(Imp (p, q), Imp (Neg q, Neg p)), Imp(Imp (Neg q, Neg p), Imp (p, q)))
    ATPProblemSolver antecedents succedent

let problem2 () =   
    let antecedents = []
    let succedent = doubleImplication (Neg (Neg p)) p
    ATPProblemSolver antecedents succedent

let problem3 () =   
    let antecedents = []
    let succedent = Imp (Neg (Imp (p, q)), Imp (q, p))
    ATPProblemSolver antecedents succedent

let problem4 () =   
    let antecedents = []
    let succedent = doubleImplication (Imp (Neg p, q)) (Imp (Neg q, p))
    ATPProblemSolver antecedents succedent

let problem5 () =   
    let antecedents = []
    let succedent = Imp (Imp (Dis (p, q), Dis (p, r)), Dis (p, Imp (q, r)))
    ATPProblemSolver antecedents succedent

let problem6 () =   
    let antecedents = []
    let succedent = Dis (p, Neg p)
    ATPProblemSolver antecedents succedent

let problem7 () =   
    let antecedents = []
    let succedent = Dis (p, Neg (Neg (Neg p)))
    ATPProblemSolver antecedents succedent

let problem8 () =   
    let antecedents = []
    let succedent = Imp (Imp (Imp (p, q), p), p)
    ATPProblemSolver antecedents succedent

let problem9 () =   
    let antecedents = []
    let succedent = Imp (Con (Con (Dis (p, q), Dis (Neg p, q)), Dis (p, Neg q)), Neg (Dis (Neg p, Neg q)))
    ATPProblemSolver antecedents succedent

let problem10 () =   
    let antecedents = [Imp (q, r); Imp (r, Con (p, q)); Imp (p, Dis (q, r))]
    let succedent = doubleImplication p q
    ATPProblemSolver antecedents succedent

let problem11 () =   
    let antecedents = []
    let succedent = doubleImplication p p
    ATPProblemSolver antecedents succedent

let problem12 () =   
    let antecedents = []
    let succedent = doubleImplication (doubleImplication (doubleImplication p q) r) (doubleImplication p (doubleImplication q r))
    ATPProblemSolver antecedents succedent

let problem13 () =   
    let antecedents = []
    let succedent = doubleImplication (Dis (p, Con (q, r))) (Con (Dis (p, q), Dis (p, r)))
    ATPProblemSolver antecedents succedent

let problem14 () =   
    let antecedents = []
    let succedent = doubleImplication (doubleImplication p q) (Con (Dis (q, Neg p), Dis (Neg q, p)))
    ATPProblemSolver antecedents succedent

let problem15 () =   
    let antecedents = []
    let succedent = doubleImplication (Imp (p, q)) (Dis (Neg p, q))
    ATPProblemSolver antecedents succedent

let problem16 () =   
    let antecedents = []
    let succedent = Dis (Imp (p, q), Imp (q, p))
    ATPProblemSolver antecedents succedent

let problem17 () =   
    let antecedents = []
    let succedent = doubleImplication (Imp (Con (p, Imp (q, r)), s)) (Con (Dis (Dis (Neg p, q), s), Dis (Dis (Neg p, Neg r), s)))
    ATPProblemSolver antecedents succedent

let problem17_LICS () =   
    let antecedents = []
    let succedent = doubleImplication (Imp (Con (p, Imp (q, r)), s)) (Con (Dis (Dis (Neg p, q), s), Dis (Dis (Neg p, Neg r), s)))
    ATPProblemSolverLICS antecedents succedent

let problems = ["Problem 1", problem1; "Problem 2", problem2; "Problem 3", problem3; "Problem 4", problem4; "Problem 5", problem5; "Problem 6", problem6; "Problem 7", problem7; "Problem 8", problem8; "Problem 9", problem9; "Problem 10", problem10; "Problem 11", problem11; "Problem 12", problem12; "Problem 13", problem13; "Problem 14", problem14; "Problem 15", problem15; "Problem 16", problem16; "Problem 17", problem17]//; "Problem 17 (with LEM-based)", problem17_LICS]

let problem_map = Map.ofList problems
let runATPProblemsTUI () =
    let mutable keepRunning = true
    while keepRunning do
        let multi_prompt = MultiSelectionPrompt<string>()
        multi_prompt.Title <- "What ATP problems should we generate solutions for?"
        multi_prompt.AddChoiceGroup ("All 17 problems", Array.ofList (List.map fst problems)) |> ignore
        let choises = AnsiConsole.Prompt(multi_prompt)
        for choise in choises do
            match Map.tryFind choise problem_map with
            | Some problem -> problem ()
            | None -> ()
        if not (makeYesNoPrompt "Want to solve more exercises?") then
            keepRunning <- false
    ()

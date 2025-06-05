open ProofSyntax
open Spectre.Console
open System.Threading
(* This function call prints and checks some written proofs *)
// PrintProofsAndCheck.printProofsAndCheck ()

(* This function call prints and check some generated CNF proofs *)
// PrintCNFProofs.printCNFProofs ()

(* This function call prints and checks some of the generated CNF proofs normalized *)
// PrintCNFProofs.printNormalizedCNFProof ()

// PrintCNFProofs.printCNFProofsAndGeneratedProofs ()

(* This function call writes boxprover syntax proofs to the file box_prover_proofs.elf *)
// WriteBoxProverProof.writeBoxProverProof ()

(* This function call prints generated proofs of intuitionistic propositional logic sequents  
   and writes the proofs in boxproover syntax to the file generated_proofs.elf 
   This uses inversion from 4.1 of ATP *)
// PrintAndWriteGeneratedProofsAndCheck.printAndWriteGeneratedProofsAndCheck ()

(* This function writes boxprover syntax proofs to the file cnf_proofs.elf *)
// WriteNormalizedCNFBoxProof.writeNormalizedCNFBoxProof ()

(* This is an ongoing experiment in trying to use the focused derivations from 4.3 of ATP.
   THOUG THIS DOES NOT WORK AT THE MOMENT! *)
// PrintFocusedDerivations.printAndWriteGeneratedProofsAndCheck ()


(* Trying out the Lambda pretty printer *)
// PrintLambda.printProofsAsLambda ()

(* Trying to automatically prove automatically generated sequents *)
// PrintAllSimpleProofsOfAutomatedSequents.proofTheStuff 3 [Pred ("A", []); Pred ("B" , [])] PrintAllSimpleProofsOfAutomatedSequents.testSequentMinimal 0
// PrintAllSimpleProofsOfAutomatedSequents.proofTheStuffParallel PrintAllSimpleProofsOfAutomatedSequents.testSequentMinimal
// PrintAllSimpleProofsOfAutomatedSequents.writeProvableSequent ()
// PrintAllSimpleProofsOfAutomatedSequents.proofTheStuffUI ()

(* JSON Experiment *)
// JSONFormula.tryItOut()

(* Cut-off heuristic test *)
// TestCutOffHeuristics.testClassicalProvedIntuitionistically()

(* Intuitionistic Counter Models *)
// PrintIntuitionisticCounterModels.printIntuitionisticCounterModels ()
// PrintIntuitionisticCounterModels.checkRiegerNishimuraFormulas ()
// PrintIntuitionisticCounterModels.printWorldTree ()

(* Brute force kripke models *)
// PrintAllModels.printAllModels ()
// PrintAllModels.printAllModelsForAtoms ()
// PrintAllModels.printAllHandWrittenModelsForTwoPreds ()
// PrintAllModels.printAllHandWrittenModelsForTwoPredsTunedSize5 ()
// PrintAllModels.printAllHandWrittenModelsForTwoPredsTunedSize6 ()
// PrintAllModels.printAllHandWrittenModelsForTwoPredsSize7 ()
// PrintAllModels.testNeedForGrowingFormula ()
// PrintAllModels.testIterDNE ()

(* Prenex Normal Form *)
// PrintPNFProofs.PNFFormulaTranslator()

(* Rieger-Nishimura Experiment*)
// RiegerNishimuraExperiment.checkRiegerNishimuraFormulas ()
// RiegerNishimuraExperiment.printCannonicalCounterModels ()
// RiegerNishimuraExperiment.checkTheorem4 ()
// RiegerNishimuraExperiment.compareCannonicalToCrip ()

(* Statistics test*)
// WriteProofGenerationStatistics.WriteStatisticsForValidSeqeunts 4 2
// WriteProofGenerationStatistics.WriteStatisticsForValidSeqeuntsInversionTest 30 2

(* LICS exercises*)
// PrintLICSExercises.PrintLICSExercises ()

AnsiConsole.MarkupLine("[green]Welcome to the Logic Toolbox![/]")

let prompt = SelectionPrompt<string>()
prompt.Title <- "Choose a tool:"
prompt.AddChoices([ 
    "Parser"
    "Proof Generator"
    "Countermodel Generator"
    "Normal Form Tools"
    "Pretty Printer"
    "Exit"
]) |> ignore

// let choice = AnsiConsole.Prompt(prompt)
// AnsiConsole.MarkupLine($"[blue]You selected:[/] {choice}")

let mutable keepRunning = true
while keepRunning do
    let choice =
      let prompt = SelectionPrompt<string>()
      prompt.Title <- "Choose a tool:"
      prompt.AddChoices(["Parser"; "Proof Generator"; "Exit"]) |> ignore
      AnsiConsole.Prompt(prompt)
    match choice with
    | "Parser" -> AnsiConsole.MarkupLine("[green]Parser selected[/]")
    | "Proof Generator" -> AnsiConsole.MarkupLine("[green]Proof Generator selected[/]")
    | "Exit" -> keepRunning <- false
    | _ -> ()
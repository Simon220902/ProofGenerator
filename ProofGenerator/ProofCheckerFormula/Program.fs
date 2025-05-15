open ProofSyntax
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

/////////////////////////////////////////////////

open PNF
open ProofChecker
open BoxProofSyntax

let P = Pred ("P", [Var "x"])
let Q = Pred ("Q", [Var "x"])
let AllP = All ("x", P)
let AllQ = All ("x", Q)
let ExiP = Exi ("x", P)
let ExiQ = Exi ("x", Q)
let formulas = 
   [
   Imp (Neg AllP, AllQ); Con (Neg AllP, AllQ); Dis (Neg AllP, AllQ);
   Imp (Neg ExiP, ExiQ); Con (Neg ExiP, ExiQ); Dis (Neg ExiP, ExiQ);
   Imp (Neg AllP, ExiQ); Con (Neg AllP, ExiQ); Dis (Neg AllP, ExiQ);
   Imp (Neg ExiP, AllQ); Con (Neg ExiP, AllQ); Dis (Neg ExiP, AllQ);
   Imp (AllP, Neg AllQ); Con (AllP, Neg AllQ); Dis (AllP, Neg AllQ);
   Imp (ExiP, Neg ExiQ); Con (ExiP, Neg ExiQ); Dis (ExiP, Neg ExiQ);
   Imp (AllP, Neg ExiQ); Con (AllP, Neg ExiQ); Dis (AllP, Neg ExiQ);
   Imp (ExiP, Neg AllQ); Con (ExiP, Neg AllQ); Dis (ExiP, Neg AllQ);
   Imp (Neg AllP, Neg AllQ); Con (Neg AllP, Neg AllQ); Dis (Neg AllP, Neg AllQ);
   Imp (Neg ExiP, Neg ExiQ); Con (Neg ExiP, Neg ExiQ); Dis (Neg ExiP, Neg ExiQ);
   Imp (Neg AllP, Neg ExiQ); Con (Neg AllP, Neg ExiQ); Dis (Neg AllP, Neg ExiQ);
   Imp (Neg ExiP, Neg AllQ); Con (Neg ExiP, Neg AllQ); Dis (Neg ExiP, Neg AllQ);
   Imp (Con(AllP, ExiQ), P); Imp (Dis(AllP, ExiQ), P); Imp (Imp(AllP, ExiQ), P);
   Imp (Q, Con(AllP, ExiQ)); Imp (Q, Dis(AllP, ExiQ)); Imp (Q, Imp(AllP, ExiQ));
   Con (Con(AllP, ExiQ), P); Con (Dis(AllP, ExiQ), P); Con (Imp(AllP, ExiQ), P);
   Con (Q, Con(AllP, ExiQ)); Con (Q, Dis(AllP, ExiQ)); Con (Q, Imp(AllP, ExiQ));
   Dis (Con(AllP, ExiQ), P); Dis (Dis(AllP, ExiQ), P); Dis (Imp(AllP, ExiQ), P);
   Dis (Q, Con(AllP, ExiQ)); Dis (Q, Dis(AllP, ExiQ)); Dis (Q, Imp(AllP, ExiQ))]    

let renamed_formulas = List.map renameQuantifiers formulas
let pnf_formulas = List.map renameQuantifiers renamed_formulas

let formula =  Imp (Neg (All ("x", Pred ("P", [Var "x"]))), All ("x'", Pred ("Q", [Var "x'"])))
let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
check true proof_to_renaming
check true proof_from_renaming

(* Rieger-Nishimura Experiment*)
// RiegerNishimuraExperiment.checkRiegerNishimuraFormulas ()
// RiegerNishimuraExperiment.printCannonicalCounterModels ()
// RiegerNishimuraExperiment.checkTheorem4 ()

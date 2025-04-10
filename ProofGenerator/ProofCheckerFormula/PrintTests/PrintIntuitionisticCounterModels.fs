module PrintIntuitionisticCounterModels

open ProofSyntax
open IntuitionisticCounterModels
open TruthTable
open InversionFocusedDerivations
open DrawIntuitionisticCounterModels


let printIntuitionisticCounterModels () =
    let A = Pred ("A", [])
    let B = Pred ("B", [])
    let C = Pred ("C", [])
    let D = Pred ("D", [])
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    // let peirces_law =
    //     let prem = Top
    //     let succedent = Imp(Imp(Imp(P, Q), P), P)
    //     let name = sprintf "Peirces Law (%s)" (ppSequent (Map.ofList [("", prem)]) succedent)
    //     let gamma = [Top]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: %b" (checkFormulaInWorld (first_w, worlds, relations) succedent)
    // let failing_formula_check =
    //     // ¬B → ⊤ → B ⊢ (B → A) → ⊤ → B
    //     let antecedent = replaceNegationWithImplicationBot (Imp (Neg P, Imp (Top, P)))
    //     let succedent = replaceNegationWithImplicationBot (Imp(Imp (P, Q), Imp (Top, P)))
    //     let name = sprintf "Failing_formula_check (%s)" (ppSequent (Map.ofList [("", antecedent)]) succedent)
    //     let gamma = [antecedent]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)


    // let failing_formula_check2 =
    //     //(A → ⊥) → ⊤ ∧ ⊥ ⊢ (A → B) → ⊤ ∧ A
    //     let antecedent = Imp (Imp (A, Bot), Con (Top, Bot))
    //     let succedent = Imp (Imp (A, B), Con (Top, A))-
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "Failing_formula_check2 (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent)]) succedent) antecedent succedent
    //     let gamma = [antecedent]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)
    
    // let failing_formula_check2_simplified =
    //     //(A → ⊥) → ⊤ ∧ ⊥ ⊢ (A → B) → ⊤ ∧ A
    //     // ~~A |- (A -> B) -> A
    //     // ~~A |- ~(~A \/ B) \/ A = (~~A /\ ~B) \/ A
    //     let antecedent = replaceNegationWithImplicationBot (Neg (Neg A))
    //     let succedent = replaceNegationWithImplicationBot (Dis (Con (Neg (Neg A), Neg B), A))
    //     let name = sprintf "Failing_formula_check2_simplified (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent)]) succedent) antecedent succedent
    //     let gamma = [antecedent]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)
        // printfn "========= Checking the other formula whether they hold in this counter model ========="
        // let antecedent' = Imp (Imp (A, Bot), Con (Top, Bot))
        // let succedent' = Imp (Imp (A, B), Con (Top, A))
        // printfn "Holds in counter-model: Antecedent'=%b | Succedent'=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent') (checkFormulaInWorld (first_w, worlds, relations) succedent')
    (*
    NON_SIMPLIFIED:
R11
  ([Axiom (set ["P"])], [R3 (R11 ([R7 (Axiom (set ["P"; "Q"]))], [], set []))],
   set [])
Valid proof:true
Models: (set [], set [set []; set ["P"]; set ["P"; "Q"]],
 map
   [(set [], set [set []; set ["P"]; set ["P"; "Q"]]);
    (set ["P"], set [set ["P"]]); 
    (set ["P"; "Q"], set [set ["P"; "Q"]])])
Holds in counter-model: Antecedent=true | Succedent=true

    SIMPLIFIED:
R6
  (R3
     (R11
        ([Axiom (set ["A"])], [R11 ([Axiom (set ["A"; "B"])], [], set ["B"])],
         set [])))
Valid proof:true
Models: (set [], set [set []; set ["A"]; set ["A"; "B"]; set ["B"]],
 map
   [(set [], set [set []; set ["A"]; set ["A"; "B"]; set ["B"]]);
    (set ["A"], set [set ["A"]]); 
    (set ["A"; "B"], set [set ["A"; "B"]]);
    (set ["B"], set [set ["A"; "B"]; set ["B"]])])

    
    
    *)


    // let failing_formula_check3 =
    //     //(A → ⊥) → ⊤ ∧ ⊥ ⊢ (A → B) → ⊤ ∧ A
    //     //~~A ⊢ (A → B) → ⊤ ∧ A

    //     let antecedent = replaceNegationWithImplicationBot (Neg (Neg P)) //(Imp (Imp (P, Bot), Con (Top, Bot)))
    //     let succedent = replaceNegationWithImplicationBot (Imp (Imp (P, Q), P))
    //     let name = sprintf "Failing_formula_check2 (%s)" (ppSequent (Map.ofList [("", antecedent)]) succedent)
    //     let gamma = [antecedent]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)


    // let found_failing_formula1 =
    //     //⊤ ⊢ ⊥ ∨ ⊥
    //     let prem = Top
    //     let succedent = Dis (Bot, Bot)
    //     let name = sprintf "Sequent %s" (ppSequent (Map.ofList [("", prem)]) succedent)
    //     let gamma = [prem]
    //     let delta = [succedent]
    //     printfn "Disproof of %s: %A" name (disprove (gamma, delta))

    // let found_failing_formula2 =
    //     //⊤ ⊢ ((⊥ → ⊥) → ⊥ → ⊥) → ((⊥ → ⊥) → ⊥)
    //     let prem = Top
    //     let top = Imp (Bot, Bot)
    //     let succedent = Imp (Imp (top, top), Imp (top, Bot))
    //     let name = sprintf "Sequent %s" (ppSequent (Map.ofList [("", prem)]) succedent)
    //     let gamma = [prem]
    //     let delta = [succedent]
    //     printfn "Disproof of %s: %A" name (disprove (gamma, delta))
    // %decide_sequent(~(b & (b --> a)), ~(((ff --> ff) # (ff --> ff)) --> b)).
    // let failing_formula_from_testing_size_6 =
    //     // ~(b & (b --> a)) |- ~(((ff --> ff) # (ff --> ff)) --> b)
    //     let antecedent = Neg (Con (B, Imp (B, A)))
    //     let succedent = Neg (Imp (Dis (Top, Top), B))
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "failing_formula_from_testing_size_6 (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
    //     let gamma = [antecedent']
    //     let delta = [succedent']
    //     let disproof = (disprove_alternative (gamma, delta)) |> Option.get
    //     let relations = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" relations
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)


    // let failing_formula_check2_simplified =
    //     // ¬B → ⊤ → A ⊢ (B → A) → ⊤ ∧ A
    //     let antecedent = Imp (Neg B, Imp (Top, A))
    //     let succedent = Imp (Imp (B, A), Con (Top, A))
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "Failing_formula_check2_simplified (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
    //     let gamma = [antecedent']
    //     let delta = [succedent']
    //     let disproof = (disprove_alternative (gamma, delta)) |> Option.get
    //     let relations = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" relations
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)
    //     let (relations', _) = makeCounterModel' disproof
    //     printfn "New Model: %A" relations'
    //     printfn "Holds in new counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel relations' antecedent) (checkFormulaInModel relations' succedent)

    

    // let similar_to_ffc3 =
    //     //¬¬A → A ⊢ ¬¬¬A ∨ A
    //     let antecedent = Imp(Neg (Neg A), A)
    //     let succedent = Dis(Neg(A), A)
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "Similar_to_ffc3 (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
    //     let gamma = [antecedent']
    //     let delta = [succedent']
    //     let disproof = (disprove_alternative (gamma, delta)) |> Option.get
    //     let relations = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" relations
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)
    //     let (relations', _) = makeCounterModel' disproof
    //     printfn "New Model: %A" relations'
    //     printfn "Holds in new counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel relations' antecedent) (checkFormulaInModel relations' succedent)

    // let failing_formula_check3 =
    //     //¬¬A → A ⊢ ¬¬¬A ∨ A
    //     let antecedent = Imp(Neg (Neg A), A)
    //     let succedent = Dis(Neg(Neg(Neg(A))), A)
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "Failing_formula_check3 (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
    //     let gamma = [antecedent']
    //     let delta = [succedent']
    //     let disproof = (disprove_alternative (gamma, delta)) |> Option.get
    //     let relations = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Prev Model: %A" relations
    //     printfn "Holds in prev counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)
    //     let (relations', _) = makeCounterModel' disproof
    //     printfn "New Model: %A" relations'
    //     printfn "Holds in new counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel relations' antecedent) (checkFormulaInModel relations' succedent)



    // Size=5, Preds=2
    // The counter models had on average 1 worlds per counter model and the largest counter model had 21 worlds
    // The largest counter model was for the sequent: ¬(B → ¬B) ⊢ ¬¬A → ⊥
    // ~(~B \/ ~B) = ~~B /\ ~~B = B
    // let many_worlds =
    //     // ¬(B → ¬B) ⊢ ¬¬A → ⊥
    //     let antecedent = Neg (Imp (B, Neg B))
    //     let succedent = Imp (Neg (Neg A), Bot)
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "many_worlds (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
    //     let gamma = [antecedent']
    //     let delta = [succedent']
    //     let disproof = (disprove_alternative (gamma, delta)) |> Option.get
    //     let relations = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" relations
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)
    //     let (relations', _) = makeCounterModel' disproof
    //     printfn "New Model: %A" relations'
    //     printfn "Holds in new counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel relations' antecedent) (checkFormulaInModel relations' succedent)

    let most_worlds_for_size_6_preds_2 =
        //¬(⊤ → ¬¬A) ⊢ ¬¬(B → ¬B)
        let antecedent = Neg (Imp (Top, Neg (Neg A)))
        let succedent = Neg (Neg (Imp (B, Neg B)))
        let antecedent' = replaceNegationWithImplicationBot antecedent
        let succedent' = replaceNegationWithImplicationBot succedent
        let name = sprintf "most_worlds_for_size_6_preds_2 (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
        let gamma = [antecedent']
        let delta = [succedent']
        let disproof = (disprove_alternative (gamma, delta)) |> Option.get
        let relations = makeCounterModel disproof
        printfn "Disproof of %s: %A" name disproof
        printfn "Valid proof:%b" (validProof gamma succedent)
        printfn "Models: %A" relations
        printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)
        let (relations', _) = makeCounterModel' disproof
        printfn "New Model: %A" relations'
        printfn "Holds in new counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel relations' antecedent) (checkFormulaInModel relations' succedent)
    
    let infinite_example_from_Korn_and_Kreitz =
        // (((A => B) => C) /\ ((D => C) => B)) => C
        let antecedent = Top
        let succedent = Imp (Con (Imp (Imp (A, B), C), Imp (Imp (D, C), B)), C)
        let antecedent' = replaceNegationWithImplicationBot antecedent
        let succedent' = replaceNegationWithImplicationBot succedent
        let name = sprintf "infinite_example_from_Korn_and_Kreitz (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
        let gamma = [antecedent']
        let delta = [succedent']
        let disproof = (disprove_alternative (gamma, delta)) |> Option.get
        let relations = makeCounterModel disproof
        printfn "Disproof of %s: %A" name disproof
        printfn "Valid proof:%b" (validProof gamma succedent)
        printfn "Models: %A" relations
        printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld relations antecedent) (checkFormulaInWorld relations succedent)
        let (relations', _) = makeCounterModel' disproof
        printfn "New Model: %A" relations'
        printfn "Holds in new counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel relations' antecedent) (checkFormulaInModel relations' succedent)
        printfn "DOT TEXT:\n%s" (makeDotForKripkeModel relations')

    ()

(*
System.AggregateException: One or more errors occurred.
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ A ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ ⊥ ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ B ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (B → ⊥) ∨ (⊥ → ⊥) ∧ ⊥)
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ B ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (B → ⊥) ∨ (⊥ → ⊥) ∧ A)
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ ⊥ ∧ (⊥ → ⊥) ∨ (B → ⊥))



Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ ⊥ ∨ (B → ⊥)
*)
module PrintIntuitionisticCounterModels

open ProofSyntax
open IntuitionisticCounterModels
open TruthTable
open InversionFocusedDerivations
open DrawIntuitionisticCounterModels
open FormulaGenerator

let printHelper model =
    sprintf "\\begin{dot2tex}\n%s\n\\end{dot2tex}\n" (makeDotForKripkeModel model)

let printIntuitionisticCounterModels () =
    let A = Pred ("A", [])
    // let B = Pred ("B", [])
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

    // let most_worlds_for_size_6_preds_2 =
    //     //¬(⊤ → ¬¬A) ⊢ ¬¬(B → ¬B)
    //     let antecedent = Neg (Imp (Top, Neg (Neg A)))
    //     let succedent = Neg (Neg (Imp (B, Neg B)))
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "most_worlds_for_size_6_preds_2 (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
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
    
    // let infinite_example_from_Korn_and_Kreitz =
    //     // (((A => B) => C) /\ ((D => C) => B)) => C
    //     let antecedent = Top
    //     let succedent = Imp (Con (Imp (Imp (A, B), C), Imp (Imp (D, C), B)), C)
    //     let antecedent' = replaceNegationWithImplicationBot antecedent
    //     let succedent' = replaceNegationWithImplicationBot succedent
    //     let name = sprintf "infinite_example_from_Korn_and_Kreitz (%s) | %A |- %A" (ppSequent (Map.ofList [("", antecedent')]) succedent') antecedent' succedent'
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
    //     printfn "DOT TEXT:\n%s" (makeDotForKripkeModel relations')

    // let smaller_counter_model_experiment =
    //     // ~~B |- A -> (~A -> B)
    //     let antecedent = Neg(Neg(B)) //Imp(Top, Imp(Top, Neg(Neg(B))))
    //     let succedent = Dis (Imp(Neg(A), B), Neg(A))
    //     // {}({A}({B}()), {B}())
    //     let w x = IntuitionisticCounterModels.B x
    //     let smaller_counter_model =
    //         w (Set.empty, Set.ofList [
    //             w (Set.singleton "A", Set.singleton (w (Set.singleton "B", Set.empty)));
    //             w (Set.singleton "B", Set.empty)
    //         ])
    //         |> translateWorldTreeToCounterModel
    //         |> snd
    //     // CRIP counter model: {}({A}({B}()), {B}(), {}({B}()))
    //     let suggested_counter_model =
    //         w (Set.empty, Set.ofList [
    //             w (Set.singleton "A", Set.singleton (w (Set.singleton "B", Set.empty)));
    //             w (Set.singleton "B", Set.empty);
    //             w (Set.empty, Set.singleton (w (Set.singleton "B", Set.empty)))
    //         ])
    //         |> translateWorldTreeToCounterModel
    //         |> snd
    //     printfn "Suggested Counter Model: %A" suggested_counter_model
    //     printfn "Holds in suggested counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel suggested_counter_model antecedent) (checkFormulaInModel suggested_counter_model succedent)
    //     printfn "Smaller Counter Model: %A" smaller_counter_model
    //     printfn "Holds in smallet counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInModel smaller_counter_model antecedent) (checkFormulaInModel smaller_counter_model succedent)

    // let growing_CRIP_counter_model =
    //     let formula_depth1 = generateFormulaForInfiniteCrip 2
    //     let crip_depth1 = disprove_alternative ([formula_depth1], [Bot]) |> Option.get
    //     let (model_depth1, num_worlds_depth1) = makeCounterModel' crip_depth1
    //     // let formula_depth2 = generateFormulaForInfiniteCrip 2
    //     // let formula_depth3 = generateFormulaForInfiniteCrip 3
    //     printfn "Formula d=1: %s" (ppFormula formula_depth1)
    //     printfn "CRIP model d=1 (#worlds=%i):\n%A" num_worlds_depth1 model_depth1
    //     printfn "LATEX:\n%s" (printHelper model_depth1)
        
        // for i in 1 .. 10 do
    
    // let larger_and_larger_counter_models_needed = // NOTHING!!
    //     let P = Pred ("P", [])
        
    //     let rec formula_gen = function
    //         | 0 -> Bot
    //         | n -> Imp (P, (formula_gen (n-1)))
        
    //     let all_counter_models =
    //         let ø = Set.empty
    //         let p = "P"
    //         Set.ofList  [ B (ø, ø)
    //                     ; B (Set.singleton p, ø)
    //                     ; B (ø, Set.singleton (B (Set.singleton p, ø)))
    //                     ; B (ø, Set.ofList [B (ø, ø); B (Set.singleton p, ø)])]
    //         |> Set.map translateWorldTreeToCounterModel
    //     for n in [0..150] do
    //         let premise' = P
    //         let formula = formula_gen n

    //         let (fitting_counter_model_opt, size) = 
    //             Set.fold (fun (opt, len1) (len2, kripke_counter_model) ->
    //                 match opt with
    //                 | None ->
    //                     let antecedent_forced_in_w1 = checkFormulaInModel kripke_counter_model premise'
    //                     let succedent_forced_in_w1 = checkFormulaInModel kripke_counter_model formula
    //                     if not succedent_forced_in_w1 then (Some kripke_counter_model, len2)
    //                     else (opt, len1)
    //                 | _ -> (opt, len1)
    //             ) (None, 0) all_counter_models
    //         if Option.isSome fitting_counter_model_opt
    //         then
    //             do printfn "Worked for %i." n
    //         else
    //             do printfn "Did not work for %i." n
    let counter_example_empty_intermediate_worlds =
        let f = Con (P, Neg Q)
        let (_, m1) = B (Set.singleton "P", Set.singleton (B (Set.singleton "Q", Set.empty)))
                    |> translateWorldTreeToCounterModel
        let (_, m2) = B (Set.singleton "P", Set.singleton (B (Set.empty, Set.singleton (B (Set.singleton "Q", Set.empty)))))
                    |> translateWorldTreeToCounterModel
        printfn "f forced in m1? %b" (checkFormulaInModel m1 f)
        printfn "f forced in m2? %b" (checkFormulaInModel m2 f)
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

// Rieger-Nishimura formulas:

let rec phi_psi n : Formula*Formula = 
    if n = 1 then (Neg (Pred ("A", [])), Pred ("A", []))
    else (fun (phi_n_min_1, psi_n_min_1) -> (Imp (phi_n_min_1, psi_n_min_1), (Dis (phi_n_min_1, psi_n_min_1)))) (phi_psi (n-1))

let checkRiegerNishimuraFormulas () =
    let check_in_counter_models f =
        let counter_models =
            let ø = Set.empty
            let p = "A"
            [ B (ø, ø)
            ; B (Set.singleton p, ø)
            ; B (ø, Set.singleton (B (Set.singleton p, ø)))
            ; B (ø, Set.ofList [B (ø, ø); B (Set.singleton p, ø)])
            ; B (ø, Set.ofList [B (ø, ø); B (ø, Set.singleton (B (Set.singleton p, ø)))])]
            |> List.map translateWorldTreeToCounterModel
            |> List.map snd
        
        List.map (fun (i, countermodel) ->
            if not (checkFormulaInModel countermodel f) then Some i
            else None
        ) (List.indexed counter_models)
        |> List.filter Option.isSome
        |> List.map Option.get

    // for i = 1 to 10 do
    for i = 6 to 10 do
        printfn "****************************** i = %i ******************************" i
        let (phi, psi) = phi_psi i
        printfn "- - - - - - - - - - - - - - φ%i - - - - - - - - - - - - - -\n%s" i (ppFormula phi)
        // Check if provable in IPL
        // printfn "Trying to find proof for phi."
        let phi_opt = iterativeDeepeningWithProof 1000 Map.empty phi
        if Option.isSome phi_opt then
            printfn "Found proof of φ%i" i
        else
            printfn "Did not find proof of φ%i" i
            let disproving_counter_models = check_in_counter_models phi |> List.map string
            if List.isEmpty disproving_counter_models then
                printfn "!!! None of the counter models disproved φ%i !!!" i
                printfn "Formula:\n%A" phi
                let crip = disprove_iterative_deepening ([replaceNegationWithImplicationBot Top], [replaceNegationWithImplicationBot phi]) |> Option.get
                let counter_model = crip |> makeCounterModelWorldTree
                printfn "Counter model in WorldTree rep: %s" (ppWorldTree counter_model)
                printfn "Counter model in Graphviz:\n%s" (makeDotForWorldTree counter_model)
                printfn "Counter model in Crip:\n%A" (crip)
                printfn "Check: %b" (checkFormulaInWorldTree counter_model phi)
            else printfn "φ%i was disproved by the following counter models: %s" i (String.concat ", " disproving_counter_models)

            
        printfn "- - - - - - - - - - - - - - ψ%i - - - - - - - - - - - - - -\n%s" i (ppFormula psi)
        let psi_opt = iterativeDeepeningWithProof 1000 Map.empty psi
        if Option.isSome psi_opt then
            printfn "Found proof of ψ%i" i
        else
            printfn "Did not find proof of ψ%i" i
            let disproving_counter_models = check_in_counter_models psi |> List.map string
            if List.isEmpty disproving_counter_models then
                printfn "!!! None of the counter models disproved ψ%i !!!" i
                printfn "Formula:\n%A" psi
                let crip = disprove_iterative_deepening ([replaceNegationWithImplicationBot Top], [replaceNegationWithImplicationBot psi]) |> Option.get
                let counter_model = crip |> makeCounterModelWorldTree
                printfn "Counter model in WorldTree rep: %s" (ppWorldTree counter_model)
                printfn "Counter model in Graphviz:\n%s" (makeDotForWorldTree counter_model)
                printfn "Counter model in Crip:\n%A" (crip)
                printfn "Check: %b" (checkFormulaInWorldTree counter_model psi)
            else printfn "ψ%i was disproved by the following counter models: %s" i (String.concat ", " disproving_counter_models)

    ()

let printWorldTree () =
    let psi5 =
        let f =
            Dis (Imp
                    (Imp
                        (Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                        Dis (Neg (Pred ("A", [])), Pred ("A", []))),
                    Dis
                        (Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                        Dis (Neg (Pred ("A", [])), Pred ("A", [])))),
                Dis
                    (Imp
                        (Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                        Dis (Neg (Pred ("A", [])), Pred ("A", []))),
                    Dis
                        (Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                        Dis (Neg (Pred ("A", [])), Pred ("A", [])))))
        let wt = B(Set.empty, Set.ofList [
                    B(Set.empty, Set.ofList [
                        B(Set.empty, Set.ofList [
                            B(Set.empty,Set.empty);
                            B(Set.singleton "A",Set.empty);
                            B(Set.empty,Set.empty)
                        ]);
                        B(Set.singleton "A", Set.empty);
                        B(Set.empty,Set.empty);
                        B(Set.empty, Set.ofList [ 
                            B(Set.singleton "A",Set.empty);
                            B(Set.singleton "A",Set.empty)
                        ]);
                        B(Set.empty, Set.ofList [
                            B(Set.empty,Set.empty);
                            B(Set.singleton "A",Set.empty);
                            B(Set.empty,Set.empty)
                        ])
                    ])
                ])
        (*
        digraph G {
            rankdir=LR;
            node [shape = circle];
            start [shape=point, style=invis];
            start -> 0 [label=""];
            6 -> 8 [label="A"];
            6 -> 9 [label=""];
            6 -> 7 [label=""];
            3 -> 5 [label="A"];
            3 -> 4 [label="A"];
            0 -> 1 [label="A"];
            0 -> 6 [label=""];
            0 -> 3 [label=""];
            0 -> 2 [label=""];
        }
        *)
        let wt' =
            // 0
            B (Set.empty, Set.ofList [
                // 1
                B (Set.singleton "A", Set.empty);
                // 2
                B (Set.empty, Set.empty);
                // 3
                B (Set.empty, Set.ofList [
                    // 4
                    B (Set.singleton "A", Set.empty);
                    // 5
                    B (Set.singleton "A", Set.empty);
                ]);
                // 6
                B (Set.empty, Set.ofList [
                    // 7
                    B (Set.empty, Set.empty);
                    // 8
                    B (Set.singleton "A", Set.empty);
                    // 9
                    B (Set.empty, Set.empty);
                ]);
                
            ])
        printfn "psi5:"
        printfn "%s" (makeDotForWorldTree wt)
        printfn "Checks? %b" (checkFormulaInWorldTree wt f)
    
    let phi6 =
        let f =
            Imp (
                Imp (
                    Imp (
                        Imp (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", []))),
                        Dis (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", [])))),
                    Dis (
                        Imp (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", []))),
                        Dis (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", []))))),
                Dis (
                    Imp (
                        Imp (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", []))),
                        Dis (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", [])))),
                    Dis (
                        Imp (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", []))),
                        Dis (
                            Imp (Neg (Pred ("A", [])), Pred ("A", [])),
                            Dis (Neg (Pred ("A", [])), Pred ("A", []))))))
        let wt = B(Set.empty, Set.ofList [
                    B(Set.empty, Set.ofList [
                        B(Set.empty, Set.ofList [
                            B(Set.empty,Set.empty);
                            B(Set.singleton "A",Set.empty);
                            B(Set.empty,Set.empty)
                        ]);
                        B(Set.singleton "A", Set.empty);
                        B(Set.empty,Set.empty);
                        B(Set.empty, Set.ofList [ 
                            B(Set.singleton "A",Set.empty);
                            B(Set.singleton "A",Set.empty)
                        ]);
                        B(Set.empty, Set.ofList [
                            B(Set.empty,Set.empty);
                            B(Set.singleton "A",Set.empty);
                            B(Set.empty,Set.empty)
                        ])
                    ])
                ])
        (*
        digraph G {
            rankdir=LR;
            node [shape = circle];
            start [shape=point, style=invis];
            start -> 0 [label=""];
            6 -> 8 [label="A"];
            6 -> 9 [label=""];
            6 -> 7 [label=""];
            3 -> 5 [label="A"];
            3 -> 4 [label="A"];
            0 -> 1 [label="A"];
            0 -> 6 [label=""];
            0 -> 3 [label=""];
            0 -> 2 [label=""];
        }
        *)
        let wt' =
            // 0
            B (Set.empty, Set.ofList [
                // 1
                B (Set.singleton "A", Set.empty);
                // 2
                B (Set.empty, Set.empty);
                // 3
                B (Set.empty, Set.ofList [
                    // 4
                    B (Set.singleton "A", Set.empty);
                    // 5
                    B (Set.singleton "A", Set.empty);
                ]);
                // 6
                B (Set.empty, Set.ofList [
                    // 7
                    B (Set.empty, Set.empty);
                    // 8
                    B (Set.singleton "A", Set.empty);
                    // 9
                    B (Set.empty, Set.empty);
                ]);
                
            ])
        printfn "phi6:"
        printfn "%s" (makeDotForWorldTree wt)
        printfn "Checks? %b" (checkFormulaInWorldTree wt f)
    ()




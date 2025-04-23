module PrintAllModels

open ProofSyntax
open IntuitionisticCounterModels
open DrawIntuitionisticCounterModels

let printAllModels () =
    let printModels num_atoms num_worlds =
        let possible_atoms = [ for c in 'A' .. 'Z' -> string c ]
        let atoms = List.take num_atoms possible_atoms |> Set.ofList
        let models = makeAllModels atoms num_worlds
        printfn "\n%i worlds %i atoms (#models=%i): %A\n" num_worlds num_atoms (models.Count) models
    // printModels 1 1
    // printModels 2 1
    // printModels 1 2
    // printModels 2 2
    // printModels 1 3
    // printModels 2 3
    // (*
    //     For 10 and 15 predicates there are 29 models, which means they must converge?
    //     (And for size=6 and preds=2, max num worlds were 70!)
    //     I think that is what the R11' optimization did so it eliminated all those pure empty to empty transitions.
    //     My suspicions seem supported by the max num worlds with R11 for size=6, preds=2, being 35.
    // *)
    printModels 2 16
    // printModels 2 15
    // printModels 4 10
    
    ()


let printHelper all_models =
    printfn "Number of models: %i" (Set.count all_models)
    List.iteri (fun i model ->
        printfn "\nModel %i:\\newline" i
        printfn "\\begin{dot2tex}\n%s\n\\end{dot2tex}\n" (makeDotForKripkeModel model)
    ) (Set.toList all_models)

let printAllModelsForAtoms () =
    let printHelper atoms =
        // let all_models = makeAllModelsForAtoms atoms |> Set.map (fun world_tree -> snd (translateWorldTreeToCounterModel world_tree))
        let all_models = makePrecAllModels atoms 4 |> Set.map (fun world_tree -> snd (translateWorldTreeToCounterModel world_tree))
        printfn "DONE GENERATING ALL MODELS!!!"
        List.iteri (fun i model ->
            printfn "\nModel %i:\\newline" i
            printfn "\\begin{dot2tex}\n%s\n\\end{dot2tex}\n" (makeDotForKripkeModel model)
        ) (List.take (min (Set.count all_models) 10) (Set.toList all_models))
    printHelper (Set.ofList ["A";"B"])
    ()

let printAllHandWrittenModelsForTwoPreds () =
    let all_models =
        let p = "A"
        let q = "B"
        let ø = Set.empty
        let wø = B (ø, ø)
        let wp = B (Set.singleton p, ø)
        let wq = B (Set.singleton q, ø)
        let wpq = B (Set.ofList [p ; q], ø)
                    // 4 :  {}() | {p}() | {q}() | {p, q}() 
        Set.ofList  [ wø ; wp ; wq ; wpq
                    // 5 : {}({p}()) | {}({q}()) | {}({p,q}()) |  {q}({p}()) | {p}({q}())
                    ; B (ø, Set.singleton wp) ; B (ø, Set.singleton wq) ; B (ø, Set.singleton wpq) ; B (Set.singleton q, Set.singleton wp) ; B (Set.singleton p, Set.singleton wq)
                    // 4 : {}({}(),{p}()) | {}({}(),{q}()) | {}({}(),{p, q}()) | {}({p}(),{q}())
                    ; B (ø, Set.ofList [wø;wp]) ; B (ø, Set.ofList [wø;wq]) ; B (ø, Set.ofList [wø; wpq]) ; B (ø, Set.ofList [wp;wq])
                    // 2 : | {}({p}(),{p, q}()) | {}({q}(),{p, q}())
                    ; B (ø, Set.ofList [wp; wpq]) ; B (ø, Set.ofList [wq; wpq])
                    // 2 : | {p}({}(),{q}()) | {q}({}(),{p}())
                    ; B (Set.singleton p, Set.ofList [wø ; wq]) ; B (Set.singleton q, Set.ofList [wø ; wp])
                    // 5 : | {}({q}(), {p}({q}())) | {}({p}(),{q}({p}()) | {}({p,q}(), {p}({q}())) | {}({p,q}(),{q}({p}()) | {}({p}({q}()),{q}({p}()))
                    ; B (ø, Set.ofList [wq; B (Set.singleton p, Set.singleton wq)])
                    ; B (ø, Set.ofList [wp; B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wpq; B (Set.singleton p, Set.singleton wq)])
                    ; B (ø, Set.ofList [wpq; B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq); B (Set.singleton q, Set.singleton wp)])
                    ]
        |> Set.map translateWorldTreeToCounterModel 
        |> Set.map snd
    printHelper all_models
    ()

let printAllHandWrittenModelsForTwoPredsTunedSize5 () =
    let all_models =
        let p = "A"
        let q = "B"
        let ø = Set.empty
        let wø = B (ø, ø)
        let wp = B (Set.singleton p, ø)
        let wq = B (Set.singleton q, ø)
        let wpq = B (Set.ofList [p ; q], ø)
        Set.ofList  [ wø
                    ; wp 
                    ; wq 
                    ; wpq // The above are necessary (They symbolize all truthtables for 2 atoms)
                    // 5 : {}({p}()) | {}({q}()) | {}({p,q}()) |  {q}({p}()) | {p}({q}())
                    ; B (ø, Set.singleton wp) // Necessary for 5 COUNTER: B → B ∧ ⊥ ⊢ (A → ⊥) ∨ A
                    ; B (ø, Set.singleton wq) // Necessary for 5 COUNTER: ⊥ ∨ A → ⊥ ⊢ ¬B ∨ B
                    // ; B (ø, Set.singleton wpq) // NOT NECESSARY FOR Size 5
                    ; B (Set.singleton q, Set.singleton wp) // Necessary for 5 COUNTER: ⊤ → B ⊢ A ∨ ¬A
                    ; B (Set.singleton p, Set.singleton wq) // Necessary for 5 COUNTER: A ∧ ⊥ ∨ A ⊢ (B → ⊥) ∨ B
                    // 4 : {}({}(),{p}()) | {}({}(),{q}()) | {}({}(),{p, q}()) | {}({p}(),{q}())
                    // ; B (ø, Set.ofList [wø;wp]) // NOT NECESSARY FOR Size 5
                    // ; B (ø, Set.ofList [wø;wq]) // NOT NECESSARY FOR Size 5
                    ; B (ø, Set.ofList [wø; wpq]) // Necessary for 5 COUNTER: ¬¬B → A ⊢ (B → ⊥) ∨ A
                    ; B (ø, Set.ofList [wp;wq]) // Necessary for 5 COUNTER: ¬(B ∧ A) ⊢ ¬A ∨ ¬B
                    // 2 : | {}({p}(),{p, q}()) | {}({q}(),{p, q}())
                    // ; B (ø, Set.ofList [wp; wpq])  // NOT NECESSARY FOR Size 5
                    // ; B (ø, Set.ofList [wq; wpq])  // NOT NECESSARY FOR Size 5
                    // 2 : | {p}({}(),{q}()) | {q}({}(),{p}())
                    // ; B (Set.singleton p, Set.ofList [wø ; wq]) // NOT NECESSARY FOR Size 5
                    // ; B (Set.singleton q, Set.ofList [wø ; wp])  // NOT NECESSARY FOR Size 5
                    // 5 : | {}({q}(), {p}({q}())) | {}({p}(),{q}({p}()) | {}({p,q}(), {p}({q}())) | {}({p,q}(),{q}({p}()) | {}({p}({q}()),{q}({p}()))
                    // ; B (ø, Set.ofList [wq; B (Set.singleton p, Set.singleton wq)]) // NOT NECESSARY FOR Size 5
                    // ; B (ø, Set.ofList [wp; B (Set.singleton q, Set.singleton wp)]) // NOT NECESSARY FOR Size 5
                    ; B (ø, Set.ofList [wpq; B (Set.singleton p, Set.singleton wq)]) // Necessary for 5 COUNTER: ¬¬(A ∧ B) ⊢ (A → B) ∨ A)
                    ; B (ø, Set.ofList [wpq; B (Set.singleton q, Set.singleton wp)]) // Necessary for 5 COUNTER: (B → A) → B ⊢ ¬¬A → B
                    // ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq); B (Set.singleton q, Set.singleton wp)]) // NOT NECESSARY FOR Size 5
                    ]
        |> Set.map translateWorldTreeToCounterModel 
        |> Set.map snd
    printHelper all_models
    ()

let printAllHandWrittenModelsForTwoPredsTunedSize6 () =
    let all_models =
        let p = "A"
        let q = "B"
        let ø = Set.empty
        let wø = B (ø, ø)
        let wp = B (Set.singleton p, ø)
        let wq = B (Set.singleton q, ø)
        let wpq = B (Set.ofList [p ; q], ø)
        Set.ofList  [ wø
                    ; wp 
                    ; wq 
                    ; wpq // The above are necessary (They symbolize all truthtables for 2 atoms)
                    // 5 | 9 : {}({p}()) | {}({q}()) | {}({p,q}()) |  {q}({p}()) | {p}({q}())
                    ; B (ø, Set.singleton wp) // Necessary for 5 COUNTER: B → B ∧ ⊥ ⊢ (A → ⊥) ∨ A
                    ; B (ø, Set.singleton wq) // Necessary for 5 COUNTER: ⊥ ∨ A → ⊥ ⊢ ¬B ∨ B
                    ; B (ø, Set.singleton wpq) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: ¬A ∨ B → A ⊢ (A → B) → A
                    ; B (Set.singleton q, Set.singleton wp) // Necessary for 5 COUNTER: ⊤ → B ⊢ A ∨ ¬A
                    ; B (Set.singleton p, Set.singleton wq) // Necessary for 5 COUNTER: A ∧ ⊥ ∨ A ⊢ (B → ⊥) ∨ B
                    // 4 | 13 : {}({}(),{p}()) | {}({}(),{q}()) | {}({}(),{p, q}()) | {}({p}(),{q}())
                    ; B (ø, Set.ofList [wø;wp]) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: ¬B ∨ (⊤ → A) ⊢ ¬¬A ∨ ¬A
                    ; B (ø, Set.ofList [wø;wq]) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: (⊤ → ⊤) ∧ ¬A ⊢ ¬¬B ∨ ¬B
                    ; B (ø, Set.ofList [wø; wpq]) // Necessary for 5 COUNTER: ¬¬B → A ⊢ (B → ⊥) ∨ A
                    ; B (ø, Set.ofList [wp;wq]) // Necessary for 5 COUNTER: ¬(B ∧ A) ⊢ ¬A ∨ ¬B
                    // 2 | 15 : | {}({p}(),{p, q}()) | {}({q}(),{p, q}())
                    ; B (ø, Set.ofList [wp; wpq])  // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER:  (B → ¬A) → A ⊢ ¬(B → ⊥) ∨ A
                    ; B (ø, Set.ofList [wq; wpq])  // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: (B → ¬A) → B ⊢ B ∨ ¬¬A
                    // 2 | 17 : | {p}({}(),{q}()) | {q}({}(),{p}())
                    ; B (Set.singleton p, Set.ofList [wø ; wq]) // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: A ∨ ¬(⊥ → B) ⊢ ¬¬B ∨ ¬B
                    ; B (Set.singleton q, Set.ofList [wø ; wp])  // NOT NECESSARY FOR Size 5 // Necessary for Size 6 COUNTER: B ∨ ¬⊥ → B ⊢ ¬¬A ∨ ¬A
                    // 5 | 22 : | {}({q}(), {p}({q}())) | {}({p}(),{q}({p}()) | {}({p,q}(), {p}({q}())) | {}({p,q}(),{q}({p}()) | {}({p}({q}()),{q}({p}()))
                    // ; B (ø, Set.ofList [wq; B (Set.singleton p, Set.singleton wq)]) // NOT NECESSARY FOR Size 5
                    // ; B (ø, Set.ofList [wp; B (Set.singleton q, Set.singleton wp)]) // NOT NECESSARY FOR Size 5
                    ; B (ø, Set.ofList [wpq; B (Set.singleton p, Set.singleton wq)]) // Necessary for 5 COUNTER: ¬¬(A ∧ B) ⊢ (A → B) ∨ A)
                    ; B (ø, Set.ofList [wpq; B (Set.singleton q, Set.singleton wp)]) // Necessary for 5 COUNTER: (B → A) → B ⊢ ¬¬A → B
                    // ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq); B (Set.singleton q, Set.singleton wp)]) // NOT NECESSARY FOR Size 5
                    ]
        |> Set.map translateWorldTreeToCounterModel 
        |> Set.map snd
    printHelper all_models
    ()

let printAllHandWrittenModelsForTwoPredsSize7 () =
    let all_models =
        let p = "A"
        let q = "B"
        let ø = Set.empty
        let wø = B (ø, ø)
        let wp = B (Set.singleton p, ø)
        let wq = B (Set.singleton q, ø)
        let wpq = B (Set.ofList [p ; q], ø)
                    // 1 world
        Set.ofList  [ wø
                    ; wp 
                    ; wq 
                    ; wpq // The above are necessary (They symbolize all truthtables for 2 atoms)
                    // {}({p}()) | {}({p}(), {}()) | {}({q}()) | {}({q}(), {}()) |
                    ; B (ø, Set.singleton wp)
                    ; B (ø, Set.ofList [wø;wp])
                    ; B (ø, Set.singleton wq)
                    ; B (ø, Set.ofList [wø;wq])
                    // {}({p,q}()) | {}({p,q}(), {}())
                    ; B (ø, Set.singleton wpq)
                    ; B (ø, Set.ofList [wø;wpq])
                    // {p}({q}()) | {p}({q}(), {}()) | {q}({p}()) | {q}({p}(), {}()) |
                    ; B (Set.singleton p, Set.singleton wq)
                    ; B (Set.singleton p, Set.ofList [wø ; wq])
                    ; B (Set.singleton q, Set.singleton wp)
                    ; B (Set.singleton q, Set.ofList [wø ; wp])
                    // {p}({q}()) | {p}({q}(), {}()) | {q}({p}()) | {q}({p}(), {}()) |
                    ; B (Set.singleton q, Set.singleton wp)
                    ; B (Set.singleton q, Set.ofList [wø; wp])
                    ; B (Set.singleton p, Set.singleton wq)
                    ; B (Set.singleton p, Set.ofList [wø; wq])
                    // {}({p}({q}())) | {}({p}({q}(), {}())) | {}({p}({q}()), {}()) | {}({p}({q}(), {}()), {}()) |
                    // {}({q}({p}())) | {}({q}({p}(), {}())) | {}({q}({p}()), {}()) | {}({q}({p}(), {}()), {}()) |
                    ; B (ø, Set.singleton (B (Set.singleton p, Set.singleton wq)))
                    ; B (ø, Set.singleton (B (Set.singleton p, Set.ofList [wø;wq])))
                    ; B (ø, Set.ofList [wø;(B (Set.singleton p, Set.singleton wq))])
                    ; B (ø, Set.ofList [wø;(B (Set.singleton p, Set.ofList [wø;wq]))])
                    ; B (ø, Set.singleton (B (Set.singleton q, Set.singleton wp)))
                    ; B (ø, Set.singleton (B (Set.singleton q, Set.ofList [wø;wp])))
                    ; B (ø, Set.ofList [wø;(B (Set.singleton q, Set.singleton wp))])
                    ; B (ø, Set.ofList [wø;(B (Set.singleton q, Set.ofList [wø;wp]))])
                    // {}({p}(), {q}()) | {}({p}(), {q}(), {}()) |
                    ; B (ø, Set.ofList [wp;wq])
                    ; B (ø, Set.ofList [wø;wp;wq])
                    // {}({p,q}(), {p}()) | {}({p,q}(), {p}(), {}()) | {}({p,q}(), {q}()) | {}({p,q}(), {q}(), {}()) |
                    ; B (ø, Set.ofList [wpq;wp])
                    ; B (ø, Set.ofList [wø;wpq;wp])
                    ; B (ø, Set.ofList [wpq;wq])
                    ; B (ø, Set.ofList [wø;wpq;wq])
                    // {}({p}(), {q}({p}())) | {}({p}(), {q}({p}()), {}()) | {}({p}(), {q}({p}(), {}())) | {}({p}(), {q}({p}(), {}()), {}()) |
                    // {}({q}(), {p}({q}())) | {}({q}(), {p}({q}()), {}()) | {}({q}(), {p}({q}(), {}())) | {}({q}(), {p}({q}(), {}()), {}()) |
                    ; B (ø, Set.ofList [wp;B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wø;wp;B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wp;B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wø;wp;B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wq;B (Set.singleton p, Set.singleton wq)])
                    ; B (ø, Set.ofList [wø;wq;B (Set.singleton p, Set.singleton wq)])
                    ; B (ø, Set.ofList [wq;B (Set.singleton p, Set.ofList [wø;wq])])
                    ; B (ø, Set.ofList [wø;wq;B (Set.singleton p, Set.ofList [wø;wq])])
                    // {}({p,q}(),{p}({q}())) | {}({p,q}(),{p}({q}(), {}())) | {}({p,q}(),{p}({q}()), {}()) | {}({p,q}(),{p}({q}(), {}()), {}()) | 
                    // {}({q,p}(),{q}({p}())) | {}({q,p}(),{q}({p}(), {}())) | {}({q,p}(),{q}({p}()), {}()) | {}({q,p}(),{q}({p}(), {}()), {}()) | 
                    ; B (ø, Set.ofList [wpq;B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wø;wpq;B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wpq;B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wø;wpq;B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.singleton wq)])
                    ; B (ø, Set.ofList [wø;wpq;B (Set.singleton p, Set.singleton wq)])
                    ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.ofList [wø;wq])])
                    ; B (ø, Set.ofList [wø;wpq;B (Set.singleton p, Set.ofList [wø;wq])])
                    // {}({p}({q}()),{q}({p}())) | {}({p}({q}()),{q}({p}()),{}()) |
                    // {}({p}({q}(),{}()),{q}({p}())) | {}({p}({q}(),{}()),{q}({p}()),{}()) |
                    // {}({p}({q}()),{q}({p}(),{}())) | {}({p}({q}()),{q}({p}(),{}()),{}()) |
                    // {}({p}({q}(),{}()),{q}({p}(),{}())) | {}({p}({q}(),{}()),{q}({p}(),{}()),{}()) |
                    ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                    // {}({p,q}(),{p}({q}()),{q}({p}())) | {}({p,q}(),{p}({q}()),{q}({p}()),{}()) |
                    // {}({p,q}(),{p}({q}(),{}()),{q}({p}())) | {}({p,q}(),{p}({q}(),{}()),{q}({p}()),{}()) |
                    // {}({p,q}(),{p}({q}()),{q}({p}(),{}())) | {}({p,q}(),{p}({q}()),{q}({p}(),{}()),{}()) |
                    // {}({p,q}(),{p}({q}(),{}()),{q}({p}(),{}())) | {}({p,q}(),{p}({q}(),{}()),{q}({p}(),{}()),{}()) |
                    ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.singleton wp)])
                    ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.singleton wq);B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wpq;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                    ; B (ø, Set.ofList [wpq;wø;B (Set.singleton p, Set.ofList [wø;wq]);B (Set.singleton q, Set.ofList [wø;wp])])
                    ]
        |> Set.map translateWorldTreeToCounterModel 
        |> Set.map snd
    printHelper all_models
    ()


let testNeedForGrowingFormula () =
    let A = Pred ("A", [])
    let b = Pred ("B", [])
    let nB = Neg b
    let nnA = Neg (Neg A)
    let model =
        let a = "A"
        let b = "B"
        let wa = B ((Set.singleton a), Set.empty)
        let wa_set = Set.singleton wa
        let wt = B (Set.empty, Set.ofList [ B (Set.singleton b, wa_set); B (Set.empty, wa_set); B (Set.singleton a, Set.empty)])
        translateWorldTreeToCounterModel wt
        |> snd
    let antecedent = nnA
    let succedent1 = Imp (nB, Imp (nB, A)) // This should be covered in the model! (i.e. be false in the model!)
    let succedent2 = Imp (nB, Imp (nB, Imp (nB, A)))
    let succedent3 = Imp (nB, Imp (nB, Imp (nB, Imp (nB, Imp (nB, Imp (nB, Imp (nB, A)))))))
    printfn "Antecedent: %b" (checkFormulaInModel model antecedent)
    printfn "Succedent1: %b" (checkFormulaInModel model succedent1)
    printfn "Succedent2: %b" (checkFormulaInModel model succedent2)
    printfn "Succedent3: %b" (checkFormulaInModel model succedent3)


// Iterated Double negation of LEM
let testIterDNE () =
    let A = Pred ("A", [])
    let rec nNegs n f = if n = 0 then f else nNegs (n-1) (Neg f)
    let lem = Dis (A, Neg A)

    let counter_model = disprove_alternative ([Top],[nNegs 2 lem]) |> Option.get |> makeCounterModel' |> fst

    
    
    printfn "Counter model: %A" counter_model

    printfn "False without no negations: %b" (checkFormulaInModel counter_model lem)
    printfn "False without two negations: %b" (checkFormulaInModel counter_model (nNegs 2 lem))
    printfn "False without four negations: %b" (checkFormulaInModel counter_model (nNegs 4 lem))
    

        


module PrintAllModels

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

        
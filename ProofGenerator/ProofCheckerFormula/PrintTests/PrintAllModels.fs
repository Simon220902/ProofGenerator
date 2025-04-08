module PrintAllModels

open IntuitionisticCounterModels

let printAllModels () =
    let printModels num_atoms num_worlds =
        let possible_atoms = [ for c in 'A' .. 'Z' -> string c ]
        let atoms = List.take num_atoms possible_atoms |> Set.ofList
        let models = makeAllModels atoms num_worlds
        printfn "\n%i worlds %i atoms (#models=%i): %A\n" num_worlds num_atoms (models.Count) models
    printModels 1 1
    printModels 2 1
    printModels 1 2
    printModels 2 2
    printModels 1 3
    printModels 2 3
    printModels 3 10
    printModels 4 10
    ()
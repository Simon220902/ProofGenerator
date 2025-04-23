module GeneratingAllIntuitionisticCounterModels

open IntuitionisticCounterModels
open System.Collections.Generic

// type WorldTree = B of Set<PredName> * Set<WorldTree>

let rec makeAllModelsOfDepthxAndLess (x : int) (predicates : List<string>) : Set<WorldTree> =
    let mutable result = Set.empty
    let work_queue = new Queue<WorldTree>()
    let ø = Set.empty
    let wø = B (ø, ø)
    let wa = B (Set.singleton "a", ø)
    let wb = B (Set.singleton "b", ø)
    let wab = B (Set.ofList ["a"; "b"], ø)
    work_queue.Enqueue(wø)
    work_queue.Enqueue(wa)
    work_queue.Enqueue(wb)
    work_queue.Enqueue(wab)
    // Add basis to workqueue
    while work_queue.Count > 0 do
        let cur_world_tree = work_queue.Dequeue()
        // add to work queue by seing if anything can be added to the worldTree
        let getChildPredicates world_trees = 
            Set.fold (fun acc elm -> match elm with B (st, _) -> Set.add st acc)Set.empty world_trees

        let rec AddPossibleWorldTrees preds tree : Set<WorldTree> =
            match tree with
            | B (preds', world_trees) ->
                let preds'' = Set.union preds preds'
                let childPredicates = getChildPredicates world_trees
                let result =
                    Set.difference childPredicates (Set.ofList [ø; Set.singleton "a"; Set.singleton "b"; Set.ofList ["a"; "b"]])
                    |> Set.filter (fun st -> not (Set.fold (fun bool pred -> bool && Set.contains pred st) true preds''))
                    |> Set.map (fun preds''' ->
                        B(preds', Set.add (B (preds''', ø)) world_trees)
                       )
                let recursive_result = 
                    Set.fold (fun acc world_tree -> 
                        let world_trees_without = Set.remove world_tree world_trees
                        AddPossibleWorldTrees preds'' world_tree
                        |> Set.map (fun world_tree' -> B (preds', Set.add world_tree' world_trees_without))
                        |> Set.union acc
                    ) Set.empty world_trees
                Set.union result recursive_result

                
        AddPossibleWorldTrees Set.empty cur_world_tree
        |> Set.iter (fun world_tree -> work_queue.Enqueue(world_tree))
        result <- Set.add cur_world_tree result
    result
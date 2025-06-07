module DrawIntuitionisticCounterModels

open System
open System.IO
open System.Diagnostics

open IntuitionisticCounterModels

// type WorldID = int
// type Transition = Set<PredName> * WorldID
// type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>

// let makeDotForKripkeModel (((w0, initial_atoms), relations) : KripkeModel) =
//     let set_atoms_to_label atoms = String.concat ", " atoms
    
//     let initial_arrow = sprintf "    start -> %i [label=\"%s\"];" w0 (set_atoms_to_label initial_atoms)
//     let other_arrows =
//         Map.fold (fun arrow_str_lst from_world_id transitions ->
//             Set.fold(fun arrow_str_lst (pred_set, to_world_id) ->
//                 let arrow_str = sprintf "    %i -> %i [label=\"%s\"];" from_world_id to_world_id (set_atoms_to_label pred_set)
//                 arrow_str::arrow_str_lst
//             ) arrow_str_lst transitions
//         ) [] relations
    
//     sprintf "digraph G {\n    rankdir=LR;\n    node [shape = circle];\n    start [shape=point, style=invis];\n%s\n}" (String.concat "\n" (initial_arrow::other_arrows))

let makeDotForWorldTree (B (initial_atoms, intitial_world_trees)) =
    let set_atoms_to_label atoms = String.concat ", " atoms
    let rec helper from_world_id this_world_id (B (atoms, world_trees)) : (string list * string list * int) = // Model
        let node = sprintf "    %i [label=\"%s\"];" this_world_id (set_atoms_to_label atoms)
        let arrow_to = sprintf "    %i -> %i;" from_world_id this_world_id
        let (nodes, arrows, max_world_tree) =
            Set.fold (fun (nodes, arrows, max_world_tree) wt ->
                let (nodes', arrows', max_world_tree') = helper this_world_id (max_world_tree+1) wt
                (nodes@nodes', arrows@arrows', max_world_tree')
            ) ([], [], this_world_id) world_trees
        (node::nodes, arrow_to::arrows, max_world_tree) 
    let initial_node_text = sprintf "    0 [label=\"%s\"];" (set_atoms_to_label initial_atoms)
    let (all_nodes, all_arrows, _) =
        Set.fold (fun (nodes, arrows, max_world_tree) wt ->
            let (nodes', arrows', max_world_tree') = helper 0 (max_world_tree+1) wt
            (nodes@nodes', arrows@arrows', max_world_tree')
        ) ([initial_node_text], [], 0) intitial_world_trees
    sprintf "digraph G {\n    rankdir=LR;\n    node [shape = circle];\n%s\n%s\n}" (String.concat "\n" all_nodes) (String.concat "\n" all_arrows)

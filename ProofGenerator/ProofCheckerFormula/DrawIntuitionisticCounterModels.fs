module DrawIntuitionisticCounterModels

open System
open System.IO
open System.Diagnostics

open IntuitionisticCounterModels

// type WorldID = int
// type Transition = Set<PredName> * WorldID
// type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>

let makeDotForKripkeModel (((w0, initial_atoms), relations) : KripkeModel') =
    let set_atoms_to_label atoms = String.concat ", " atoms
    
    let initial_arrow = sprintf "    start -> %i [label=\"%s\"];" w0 (set_atoms_to_label initial_atoms)
    let other_arrows =
        Map.fold (fun arrow_str_lst from_world_id transitions ->
            Set.fold(fun arrow_str_lst (pred_set, to_world_id) ->
                let arrow_str = sprintf "    %i -> %i [label=\"%s\"];" from_world_id to_world_id (set_atoms_to_label pred_set)
                arrow_str::arrow_str_lst
            ) arrow_str_lst transitions
        ) [] relations
    
    sprintf "digraph G {\n    rankdir=LR;\n    node [shape = circle];\n    start [shape=point, style=invis];\n%s\n}" (String.concat "\n" (initial_arrow::other_arrows))

let makeDotForWorldTree (B (initial_atoms, intitial_world_trees)) =
    let set_atoms_to_label atoms = String.concat ", " atoms
    let initial_arrow = sprintf "    start -> %i [label=\"%s\"];" 0 (set_atoms_to_label initial_atoms)
    let rec helper from_world_id this_world_id (B (atoms, world_trees)) : (string list * int) = // Model
        let arrow_to = sprintf "    %i -> %i [label=\"%s\"];" from_world_id this_world_id (set_atoms_to_label atoms)
        Set.fold (fun (str_list, max_world_tree) wt ->
            let (str_list', max_world_tree') = helper this_world_id (max_world_tree+1) wt
            (str_list@str_list', max_world_tree')
        ) ([arrow_to], this_world_id) world_trees
    let (all_arrows, _) =
        Set.fold (fun (str_list, max_world_tree) wt ->
            let (str_list', max_world_tree') = helper 0 (max_world_tree+1) wt
            (str_list@str_list', max_world_tree')
        ) ([initial_arrow], 0) intitial_world_trees
    sprintf "digraph G {\n    rankdir=LR;\n    node [shape = circle];\n    start [shape=point, style=invis];\n%s\n}" (String.concat "\n" all_arrows)



    //type WorldTree = B of Set<PredName> * Set<WorldTree>


let runGraphviz (dotFilePath: string) (outputFilePath: string) =
    let processInfo = new ProcessStartInfo()
    processInfo.FileName <- "dot"
    processInfo.Arguments <- sprintf "-Tpng %s -o %s" dotFilePath outputFilePath
    processInfo.RedirectStandardOutput <- true
    processInfo.UseShellExecute <- false

    use p = new Process()
    p.StartInfo <- processInfo
    p.Start() |> ignore
    p.WaitForExit()



// let generateDotFile filePath (startState : FA.StartState) (transitions : (FA.State*char*FA.State) list) (accepting : FA.State list) =
//   let collectEdges transitions =
//     let transitionMap : Map<(State*State), (char list)> = List.fold (fun acc (s1, sym, s2) ->
//                                                                       match Map.tryFind (s1, s2) acc with
//                                                                         | Some s ->
//                                                                           let s_ = sym::s
//                                                                           Map.add (s1, s2) s_ acc
//                                                                         | None ->
//                                                                           Map.add (s1, s2) [sym] acc
//                                                                     ) Map.empty transitions
//     // Reduce the transitions to a [...] form if they are over some length k = 5 (or some other number) (this method is slightly inefficient but I don't care)
//     let commaSeperate (charList : char list) : string = String.Join(",", charList |> List.map (fun c -> if c = '\\' then "\\\\" else (string c)))
//     let groupChars (charList : char list) : string =
//       let charSet = (Set.ofList charList)
      
//       let group charSet : (char*char) list =
        
//         let rec makeOneGroup charSet startChar prevChar : (char*char)*Set<char> =
//           let minChar = Set.minElement charSet
//           let restOfChars = Set.remove minChar charSet
//           if (int prevChar+1) <> (int minChar) then
//             ((startChar, prevChar), charSet)
//           else
//             if Set.count restOfChars > 0 then
//               makeOneGroup restOfChars startChar minChar
//             else ((startChar, minChar), restOfChars)
        
//         let rec groupHelper groupList charSet =
//           if (Set.count charSet) = 0 then
//             groupList
//           else
//             if (Set.count charSet) = 1 then
//               let lastChar = Set.minElement charSet
//               (lastChar,lastChar)::groupList
//             else
//               let (newGroup, newCharSet) = makeOneGroup (Set.remove (Set.minElement charSet) charSet) (Set.minElement charSet) (Set.minElement charSet)
//               groupHelper (newGroup::groupList) newCharSet
        
//         groupHelper [] charSet
      
//       let groupString =
//         let groups = List.fold (fun acc (c1, c2) -> if c1 = c2 then acc+(string c1) else acc+(string c1)+"-"+(string c2)) "" (group charSet)
//         ("["+groups+"]")
//       groupString
//     let k = 5
//     let transitions = List.map (fun ((s1, s2), sym) -> if (List.length sym) > k then (s1, (groupChars sym), s2) else (s1, (commaSeperate sym), s2)) (Map.toList transitionMap)
//     transitions


//   let stateToString (state : FA.State) =
//     let sid = match state with | Accepting sid  -> sid | NonAccepting sid -> sid
//     match sid with
//       | NumId n -> string n
//       | CharId c -> string c
//       | StrId s -> s
  
//   let digraphHeader = "digraph G {\n    rankdir=LR;\n    node [shape = circle];\n    start [shape=point, style=invis];\n"
//   let digraphStartArrow start = $"    start -> {stateToString (match start with Start s -> s)};\n"
//   let digraphEdgeLine (n1 : FA.State) (sym : string) (n2 : FA.State) = $"    {(stateToString n1)} -> {(stateToString n2)} [label = \"{sym}\"];\n"
//   let digraphAcceptNodeLine n = $"    {(stateToString n)} [shape = doublecircle];\n"
//   let digraphFooter = "}"
//   let uncurry3 f (a, b, c) = f a b c
//   let dotContent =  [digraphHeader]
//                   @ [digraphStartArrow startState]
//                   @ (List.map (digraphEdgeLine |> uncurry3) (collectEdges transitions))
//                   @ (List.map digraphAcceptNodeLine accepting)
//                   @ [digraphFooter]
//                   |> String.concat ""
//   File.WriteAllText(filePath, dotContent)

// let generateDotFileNFA (filePath : string) (nfa : FA.NFA) =
//   let NFASymbolToChar (sym : FA.NFASymbol) =
//     match sym with
//       | NFASymbol c -> c
//       | Epsilon -> 'ε'
//   let transitions = List.map (fun (s1, sym, s2) -> (s1, (NFASymbolToChar sym), s2)) nfa.Transitions
//   generateDotFile filePath nfa.Start transitions nfa.AcceptingStates

// let generateDotFileDFA (filePath : string) (dfa : FA.DFA) =
//   let DFASymbolToChar (sym : FA.DFASymbol) = match sym with Symbol c -> c
//   let transitions = Map.foldBack (fun (s1, sym) s2 l -> (s1, (DFASymbolToChar sym), s2)::l) dfa.Transitions []
//   generateDotFile filePath dfa.Start transitions dfa.AcceptingStates

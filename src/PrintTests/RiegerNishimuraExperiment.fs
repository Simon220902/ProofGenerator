module RiegerNishimuraExperiment

open ProofSyntax
open ProofUtilityFunctions
open IntuitionisticCounterModels
open DrawIntuitionisticCounterModels
open InversionDerivation

let rec generateCanonicalCounterModel n : WorldTree =
    let gen = generateCanonicalCounterModel
    match n with
    | 1 -> B (Set.singleton "A", Set.empty)
    | 2 -> B (Set.empty, Set.empty)
    | 3 -> B (Set.empty, Set.singleton (gen 1))
    | n -> B (Set.empty, Set.ofList [gen (n-2); gen (n-3)])

// Rieger-Nishimura formulas:
let rec phi_psi n : Formula*Formula = 
    if n = 1 then (Neg (Pred ("A", [])), Pred ("A", []))
    else
        let (phi_n_min_1, psi_n_min_1) = (phi_psi (n-1))
        (Imp (phi_n_min_1, psi_n_min_1), (Dis (phi_n_min_1, psi_n_min_1)))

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

    for i = 1 to 10 do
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
                let crip = disprove ([replaceNegationWithImplicationBot Top], [replaceNegationWithImplicationBot phi]) |> Option.get
                let counter_model = crip |> makeCounterModelWorldTree
                printfn "Counter model in WorldTree rep: %s" (ppWorldTree counter_model)
                printfn "Counter model in Graphviz:\n%s" (makeDotForWorldTree counter_model)
                // printfn "Counter model in Crip:\n%A" (crip)
                printfn "Check: %b" (checkFormulaInWorldTree counter_model phi)
            else printfn  "φ%i was disproved by the following counter models: %s" i (String.concat ", " disproving_counter_models)
        
        
            
        printfn "- - - - - - - - - - - - - - ψ%i - - - - - - - - - - - - - -\n%s" i (ppFormula psi)
        let psi_opt = iterativeDeepeningWithProof 1000 Map.empty psi
        if Option.isSome psi_opt then
            printfn "Found proof of ψ%i" i
        else
            printfn "Did not find proof of ψ%i" i
            let disproving_counter_models = check_in_counter_models psi |> List.map string
            if List.isEmpty disproving_counter_models then
                printfn "!!! None of the counter models disproved ψ%i !!!" i
                let crip = disprove ([replaceNegationWithImplicationBot Top], [replaceNegationWithImplicationBot psi]) |> Option.get
                let counter_model = crip |> makeCounterModelWorldTree
                printfn "Counter model in WorldTree rep: %s" (ppWorldTree counter_model)
                printfn "Counter model in Graphviz:\n%s" (makeDotForWorldTree counter_model)
                // printfn "Counter model in Crip:\n%A" (crip)
                printfn "Check: %b" (checkFormulaInWorldTree counter_model psi)
            else printfn  "ψ%i was disproved by the following counter models: %s" i (String.concat ", " disproving_counter_models)

    ()

let printCannonicalCounterModels () =
    // You can render them here: https://dreampuf.github.io/GraphvizOnline/?engine=dot
    for i = 1 to 10 do
        let cm = generateCanonicalCounterModel i
        printfn "Canonical counter model H%i:\n%s\n" i (makeDotForWorldTree cm)

(*
    From: "The model checking problem for propositional intuitionistic logic with one variable is AC1-complete"
    Theorem 4. ([14],cf.[8, Chap.6, Thm.8]) For every n and every k holds:
    1. Hn,n|= ψk iﬀ n≤k (i.e. k∈{n,n+ 1,...}), and
    2. Hn,n|= ϕk iﬀ n<k or n= k+ 1 (i.e. k∈{n−1}∪{n+ 1,n+ 2,...}).
*)

let checkTheorem4 () =
    let sparse_printf s =
        printf "%s" s
        // ()
    let full_printfn s =
        // printfn "%s" s
        ()
    printfn         "==========================  Theorem 4 Test  =========================="
    sparse_printf "k = "
    let rec helper k max_k canonical_models =
        if k <= max_k then
            full_printfn (sprintf "************************** Testing for k=%i **************************" k)
            sparse_printf (sprintf "%i, " k)
            let (phi_k, psi_k) = phi_psi k
            let hkp = generateCanonicalCounterModel k
            let hkp1 = generateCanonicalCounterModel (k+1)
            let hkp2 =generateCanonicalCounterModel (k+2)
            let canonical_models' = canonical_models@[hkp;hkp1;hkp2]
            List.iteri (fun i cm ->
                let n = i+1
                if n = k then
                    full_printfn (sprintf  "n = k = %i" k)
                    if not (checkFormulaInWorldTree cm psi_k) then printfn "\n❌ - ψ%i did not hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ψ%i did hold in H%i" k n)
                elif n = (k+1) then
                    full_printfn (sprintf  "n = k+1 = %i" (k+1))
                    if not (checkFormulaInWorldTree cm phi_k) then printfn "\n❌ - ϕ%i did not hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ϕ%i did hold in H%i" k n)
                    if checkFormulaInWorldTree cm psi_k then printfn "\n❌ - ψ%i did hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ψ%i did not hold in H%i" k n)
                elif n < k then
                    full_printfn (sprintf  "n < k = %i" k)
                    if not (checkFormulaInWorldTree cm phi_k) then printfn "\n❌ - ϕ%i did not hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ϕ%i did hold in H%i" k n)
                    if not (checkFormulaInWorldTree cm psi_k) then printfn "\n❌ - ψ%i did not hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ψ%i did hold in H%i" k n)
                elif n > (k+1) then
                    full_printfn (sprintf  "n > %i" (k+1))
                    if checkFormulaInWorldTree cm phi_k then printfn "\n❌ - ϕ%i did hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ϕ%i did not hold in H%i" k n)
                    if checkFormulaInWorldTree cm psi_k then printfn "\n❌ - ψ%i did hold in H%i" k n
                    else full_printfn (sprintf  "✅ - ψ%i did not hold in H%i" k n)
                else printfn "THIS CASE SHOULD NEVER BE HIT"
            ) canonical_models'
            helper (k+1) max_k (canonical_models@[hkp])
        else ()
    helper 1 10 []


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

let compareCannonicalToCrip () =
    let compareCannonicalModelI i =

        let (phi_i, _) = phi_psi i
        let (_, psi_i_m_1) = phi_psi (i-1)
        let canonical_model = generateCanonicalCounterModel i
        printfn "Cannonical model %i: %s" i (ppWorldTree canonical_model)
        let crip_psi_i_m_1 = disprove ([], [replaceNegationWithImplicationBot psi_i_m_1]) |> Option.get |> makeCounterModelWorldTree
        printfn "CRIP model for psi_%i-1: %s" i (ppWorldTree crip_psi_i_m_1)
        printfn "Which models does not disprove psi_%i-1" i
        if checkFormulaInWorldTree canonical_model psi_i_m_1 then printfn "---- OH NO WAS TRUE IN CANNONICAL MODEL"
        if checkFormulaInWorldTree crip_psi_i_m_1 psi_i_m_1 then printfn "---- OH NO WAS TRUE IN CRIP FOR PSI_I+1"
        printfn "CANNONICAL MODEL GRAPHVIX:\n%s" (makeDotForWorldTree canonical_model)
        printfn "CRIP MODEL GRAPHVIX:\n%s" (makeDotForWorldTree crip_psi_i_m_1)
        let crip_phi_i = disprove ([], [replaceNegationWithImplicationBot phi_i]) |> Option.get |> makeCounterModelWorldTree
        printfn "CRIP model for phi_%i: %s" i (ppWorldTree crip_phi_i)
        let check_in_all_models f =
            if checkFormulaInWorldTree canonical_model f then printfn "---- OH NO WAS TRUE IN CANNONICAL MODEL"
            if checkFormulaInWorldTree crip_phi_i f then printfn "---- OH NO WAS TRUE IN CRIP FOR PHI_I"
            if checkFormulaInWorldTree crip_psi_i_m_1 f then printfn "---- OH NO WAS TRUE IN CRIP FOR PSI_I+1"
            // List.fold (fun b wt ->
            //     b || (checkFormulaInWorldTree wt f)
            // ) false [canonical_model; crip_phi_i; crip_psi_i_p_1]
        printfn "Which models does not disprove psi_%i-1" i
        check_in_all_models psi_i_m_1 |> ignore
        printfn "Which models does not disprove phi_%i" i
        check_in_all_models phi_i |> ignore
        ()
    for i = 2 to 10 do
        printfn "****************************** i = %i ******************************" i
        compareCannonicalModelI i

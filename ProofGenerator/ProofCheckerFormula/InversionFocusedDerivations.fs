module InversionFocusedDerivations

open ProofSyntax


(*
The system presented in ATP chapter 4.1
*)

type SuccedentType = Active | Passive
//               PassiveAssumptions ; ActiveAssumptions ==> Active (Formula?) ; Passive (Formula?)
type FocusedSequent = (List<Formula> * List<Formula>) * (SuccedentType * Formula)


type FocusedProof =
    // Propositional Right Asynchronous Rules
    | ConR of (FocusedProof * FocusedProof)
    | TopR
    | ImpR of FocusedProof
    | RR of FocusedProof
    // Propositional Left Asynchronous Rules
    | ConL of FocusedProof
    | TopL of FocusedProof
    | DisL of FocusedProof * FocusedProof
    | BotL
    | LL of FocusedProof
    // Propositional Right Synchronous Rules
    | DisR1 of FocusedProof
    | DisR2 of FocusedProof
    // Propositional Left Synchronous Rules
    | ImpL of FocusedProof * FocusedProof
    // Initial sequents
    | Init

let rec searchProcedure depth ((delta, omega), (suc_tp, f)) : FocusedProof =
    let sp = searchProcedure (depth-1)
    if depth = 0 then failwith "Max depth reached"
    
    match ((delta, omega), (suc_tp, f)) with
    | ((_, []), (Passive, P)) when List.contains P delta -> Init
    | ((prem::prems, []), (Passive, R)) ->
        // "Guess an inference rule to reduce the goal." p. 72
        let tryRightSynchronous =
            match R with
            // Does one of the right synchronous ones match?
            | Dis (A, B) ->
                // Two choices DisR1 or DisR2
                let tryDisR1 =
                    try Some (DisR1 (sp ((delta, []), (Active, A))))
                    with _ -> None
                let tryDisR2 =
                    try Some (DisR2 (sp ((delta, []), (Active, B))))
                    with _ -> None
                if Option.isSome tryDisR1 then tryDisR1
                elif Option.isSome tryDisR2 then tryDisR2
                else None
            | _ -> None
        if Option.isSome tryRightSynchronous then Option.get tryRightSynchronous
        else
            match prem with
            // Does one of the left synchronous ones match?
            | Imp (A, B) ->
                let subproofA = sp ((delta, []), (Active, A))
                let subproofR = sp ((delta, [B]), (Passive, R))
                ImpL (subproofA, subproofR)
            | _ -> failwith "Did not match left synchronous rule!"
    | ((_, _), (Active, _)) ->
        // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
        // The unique applicable rules will be one of the right asynchronous ones.
        match f with
        | Con (A, B) ->
            let A_proof = sp ((delta, omega), (Active, A))
            let B_proof = sp ((delta, omega), (Active, B))
            ConR (A_proof, B_proof)
        | Top -> TopR
        | Imp (A, B) ->
            let B_proof = sp ((delta, A::omega), (Active, B))
            ImpR B_proof
        | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
        | _ -> sp ((delta, omega), (Passive, f))
    | ((_, prem::prems), (_, _)) ->
        // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
        // The unique applicable rules will be one of the left asynchronous ones.
        match prem with
        | Con (A, B) ->
            let omega' = B::A::prems
            ConL (sp ((delta, omega'), (suc_tp, f)))
        | Top ->
            TopL (sp ((delta, prems), (suc_tp, f)))
        | Dis (A, B) ->
            let omega1 = A::prems
            let omega2 = B::prems
            let subproof1 = sp ((delta, omega1), (suc_tp, f))
            let subproof2 = sp ((delta, omega2), (suc_tp, f))
            DisL (subproof1, subproof2)
        | Bot -> BotL
        | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
        | L ->
            LL (sp ((L::delta, prems), (suc_tp, f)))
    | _ -> failwithf "..."

type ProofRefs = Map<Formula, Proof>

let pickFreeAssumptionNameInProofRefs proof_refs name =
    let assumption_names =
        Map.toList proof_refs
        |> List.map snd
        |> List.map getAssumptions
        |> Set.unionMany
    let rec namePicker name =
        if Set.contains name assumption_names then namePicker (name+"'")
        else name
    namePicker name
(*
"In order to prove a sequent Gamma ==> A, we initialize our inversion-based procedure with the sequent
* ; Gamma ==> A ; *" on p. 65
*)

let iterativeDeepening max_depth ((delta, omega), (suc_tp, f)) =
    let rec helper cur_depth =
        if cur_depth >= max_depth then None
        else 
            try Some (searchProcedure cur_depth ((delta, omega), (suc_tp, f)))
            with _ -> helper (cur_depth + 1)
    helper 10


let rec searchProcedureWithProof depth proof_refs ((delta, omega), (suc_tp, f)) : (FocusedProof * Proof) option =
    let sp_pr = searchProcedureWithProof (depth-1) proof_refs
    let sp = searchProcedureWithProof (depth-1)
    if depth = 0 then None
    else
    match ((delta, omega), (suc_tp, f)) with
    | ((_, []), (Passive, P)) when List.contains P delta ->
        printfn "Tring to use: Init"
        match Map.tryFind P proof_refs with
        | Some proof -> Some (Init, proof)
        | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula P)
    | ((prem::prems, []), (Passive, R)) ->
        // "Guess an inference rule to reduce the goal." p. 72
        // tryRightSynchronous
        match R with
        // Does one of the right synchronous ones match?
        | Dis (A, B) ->
            printfn "Tring to use: DisR1"
            // Two choices DisR1 or DisR2
            // Try DisR1
            match sp_pr ((delta, []), (Active, A)) with
            | Some (inv_proof, proof) -> Some (DisR1 inv_proof, DisI1 (proof, B))
            | None -> // Try DisR2
                printfn "Tring to use: DisR2"
                match sp_pr ((delta, []), (Active, B)) with
                | Some (inv_proof, proof) -> Some (DisR2 inv_proof, DisI2 (A, proof))
                | None -> None
        | _ -> 
            match prem with
            // Does one of the left synchronous ones match?
            | Imp (A, B) ->
                let subproofsA = sp_pr ((delta, []), (Active, A))
                match subproofsA with
                | Some (inv_proofA, proofA) ->
                    let proofB =
                        match Map.tryFind (Imp (A, B)) proof_refs with
                        | Some proof_A_imp_B -> ImpE (proof_A_imp_B, proofA)
                        | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula prem)
                    let subproofsR = sp (Map.add B proofB proof_refs) ((delta, [B]), (Passive, R))
                    match subproofsR with
                    | Some (inv_proofR, proofR) ->
                        Some (ImpL (inv_proofA, inv_proofR), proofR)
                    | None -> None
                | None -> None
            | _ -> None
    | ((_, _), (Active, _)) ->
        // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
        // The unique applicable rules will be one of the right asynchronous ones.
        match f with
        | Con (A, B) ->
            printfn "Trying to use: ConR"
            let A_subproofs = sp_pr ((delta, omega), (Active, A))
            let B_subproofs = sp_pr ((delta, omega), (Active, B))
            match (A_subproofs, B_subproofs) with
            | (Some (inv_proofA, proofA), Some (inv_proofB, proofB)) ->
                Some (ConR (inv_proofA, inv_proofB), ConI (proofA, proofB))
            | _ -> None
        | Top ->
            printfn "Tring to use: TopR"
            failwith "Should we add a TopI to our rules???"
        | Imp (A, B) ->
            printfn "Trying to use: ImpR"
            let imp_assump_name = pickFreeAssumptionNameInProofRefs proof_refs "imp_assump"
            let B_subproofs = sp (Map.add A (Assumption imp_assump_name) proof_refs) ((delta, A::omega), (Active, B))
            match B_subproofs with
            | Some (inv_proofB, proofB) ->
                Some (ImpR inv_proofB, ImpI ((imp_assump_name, A), proofB))
            | None -> None
        | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
        | _ ->
            printfn "Tring to use: RR"
            match sp_pr ((delta, omega), (Passive, f)) with // RR rule
            | Some (inv_proof, proof) -> Some (RR inv_proof, proof)
            | None -> None
    | ((_, prem::prems), (_, _)) ->
        // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
        // The unique applicable rules will be one of the left asynchronous ones.
        match prem with
        | Con (A, B) ->
            printfn "Tring to use: ConL"
            let omega' = B::A::prems
            let proof_refs' =
                match Map.tryFind prem proof_refs with
                | Some proof ->
                    Map.add A (ConE1 proof) proof_refs
                    |> Map.add B (ConE2 proof)
                | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
            match sp proof_refs' ((delta, omega'), (suc_tp, f)) with
            | Some (inv_proof, proof) -> Some (ConL inv_proof, proof)
            | None -> None
        | Top ->
            printfn "Tring to use: TopL"
            match sp_pr ((delta, prems), (suc_tp, f)) with
            | Some (inv_proof, proof) -> Some (TopL inv_proof, proof)
            | None -> None
        | Dis (A, B) ->
            printfn "Tring to use: DisL"
            let dis_proof =
                match Map.tryFind prem proof_refs with
                | Some proof -> proof
                | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
            let assumpA = pickFreeAssumptionNameInProofRefs proof_refs "assump_dis_e_A"
            let assumpB = pickFreeAssumptionNameInProofRefs proof_refs "assump_dis_e_B"
            let omega1 = A::prems
            let omega2 = B::prems
            match sp (Map.add A (Assumption assumpA) proof_refs) ((delta, omega1), (suc_tp, f)) with
            | Some (inv_proof1, proof1) ->
                match sp (Map.add B (Assumption assumpB) proof_refs) ((delta, omega2), (suc_tp, f)) with
                | Some (inv_proof2, proof2) ->
                    Some (DisL (inv_proof1, inv_proof2), DisE (dis_proof, (assumpA, proof1), (assumpB, proof2)))
                | None -> None
            | None -> None
        | Bot ->
            printfn "Tring to use: BotL"
            let bot_proof =
                match Map.tryFind prem proof_refs with
                | Some proof -> proof
                | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
            Some (BotL, BotE (bot_proof, f))
        | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
        | L ->
            printfn "Tring to use: LL"
            match sp_pr ((L::delta, prems), (suc_tp, f)) with
            | Some (inv_proof, proof) -> Some (LL inv_proof, proof)
            | None -> None
    | _ -> failwithf "None of the cases matched in searchProcedureWithProof for %s ; %s ==> %s" (String.concat ", " (List.map ppFormula delta)) (String.concat ", " (List.map ppFormula omega)) (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))

(*
"In order to prove a sequent Gamma ==> A, we initialize our inversion-based procedure with the sequent
* ; Gamma ==> A ; *" on p. 65
*)

let iterativeDeepeningWithProof max_depth (proof_refs : Map<Formula, Proof>) (succedent : Formula) =
    let omega =
        Map.toList proof_refs
        |> List.map fst
    let rec helper cur_depth =
        if cur_depth >= max_depth then
            printfn "GOT OVER MAX DEPTH"
            None
        else
            match searchProcedureWithProof cur_depth proof_refs (([], omega), (Active, succedent)) with
            | None -> helper (cur_depth + 1)
            | res -> res
    helper 10

module FocusedDerivations

open ProofSyntax


(*
The system presented in ATP chapter 4.3
*)
type Synchronosity = Asynchronous | Synchronous
type SuccedentType = Active | Passive
//               PassiveAssumptions ; ActiveAssumptions ==> Active (Formula?) ; Passive (Formula?)
type FocusedSequent = (List<Formula> * List<Formula>) * Synchronosity * (SuccedentType * Formula)

type FocusedProof =
    // Propositional Right Synchronous Rules
    | DisR1 of FocusedProof
    | DisR2 of FocusedProof
    | BlurR of FocusedProof
    // Propositional Left Synchronous Rules
    | ImpL of FocusedProof * FocusedProof
    | ConL1 of FocusedProof
    | ConL2 of FocusedProof
    | BlurL of FocusedProof
    // Initial sequents
    | Init
    | ConR of (FocusedProof * FocusedProof)
    | TopR
    | ImpR of FocusedProof
    | RR of FocusedProof
    // Propositional Left Asynchronous Rules
    | ConL of FocusedProof
    | TopL of FocusedProof
    | DisL of (FocusedProof * FocusedProof)
    | BotL
    | LL of FocusedProof
    // Focus rules
    | FocusR of FocusedProof
    | FocusL of FocusedProof

type ProofRefs = Map<Formula, Proof>

// I think we may need to do some reduction in the FocusL step?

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

let rec searchProcedureWithProof depth proof_refs ((delta, omega), sync, (suc_tp, f)) : (FocusedProof * Proof) option =
    let sp_pr ((delta, omega), (suc_tp, f)) = searchProcedureWithProof (depth-1) proof_refs ((delta, omega), sync, (suc_tp, f))
    let sp proof_refs ((delta, omega), (suc_tp, f)) = searchProcedureWithProof (depth-1) proof_refs ((delta, omega), sync, (suc_tp, f))
    if depth = 0 then None
    else
    match sync with
    | Asynchronous ->
        match ((delta, omega), (suc_tp, f)) with
        | ((_, _), (Active, _)) -> // Right asynchronous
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
                printfn "Trying to use: TopR"
                failwith "Should we add a TopI to our rules???"
            | Imp (A, B) ->
                printfn "Trying to use: ImpR"
                let imp_assump_name = pickFreeAssumptionNameInProofRefs proof_refs "imp_assump"
                let B_subproofs = sp (Map.add A (Assumption imp_assump_name) proof_refs) ((delta, A::omega), (Active, B))
                match B_subproofs with
                | Some (inv_proofB, proofB) ->
                    Some (ImpR inv_proofB, ImpI ((imp_assump_name, A), proofB))
                | None -> None
            | Exi _ | All _ | Eq _ | Neg _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
            | Dis _ | Bot | Pred _ ->
                printfn "Trying to use: RR"
                match sp_pr ((delta, omega), (Passive, f)) with // RR rule
                | Some (inv_proof, proof) -> Some (RR inv_proof, proof)
                | None -> None
        | ((_, prem::prems), (Passive, _)) -> // Left asynchronous
            // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
            // The unique applicable rules will be one of the left asynchronous ones.
            match prem with
            | Con (A, B) ->
                printfn "Trying to use: ConL"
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
                printfn "Trying to use: TopL"
                match sp_pr ((delta, prems), (suc_tp, f)) with
                | Some (inv_proof, proof) -> Some (TopL inv_proof, proof)
                | None -> None
            | Dis (A, B) ->
                printfn "Trying to use: DisL"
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
                printfn "Trying to use: BotL"
                let bot_proof =
                    match Map.tryFind prem proof_refs with
                    | Some proof -> proof
                    | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
                Some (BotL, BotE (bot_proof, f))
            | Exi _ | All _ | Eq _ | Neg _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
            | Imp _ | Pred _ ->
                printfn "Trying to use: LL"
                match sp_pr ((prem::delta, prems), (suc_tp, f)) with
                | Some (inv_proof, proof) -> Some (LL inv_proof, proof)
                | None -> None
        | ((prem::prems, []), (Passive, R)) ->
            match R with
            | Dis _ | Bot -> // Use FocusR
                printfn "Trying to use: FocusR"
                match (searchProcedureWithProof (depth-1) proof_refs ((delta, omega), Synchronous, (suc_tp, f))) with
                | Some (inv_proof, proof) -> Some (FocusR inv_proof, proof)
                | None -> None
            | _ -> // Use FocusL
                printfn "Trying to use: FocusL"
                match (searchProcedureWithProof (depth-1) proof_refs ((delta, prem::omega), Synchronous, (suc_tp, f))) with
                | Some (inv_proof, proof) -> Some (FocusL inv_proof, proof)
                | None -> None
        | _ ->
            printfn "None of the cases matched in searchProcedureWithProof for %s ; %s =a=> %s" (String.concat ", " (List.map ppFormula delta)) (String.concat ", " (List.map ppFormula omega)) (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))
            None

    | Synchronous ->
        match ((delta, omega), (suc_tp, f)) with
        | ((_, Q::[]), (Passive, P)) when Q = P -> // Init
            printfn "Trying to use: Init"
            match Map.tryFind P proof_refs with
            | Some proof -> Some (Init, proof)
            | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula P)
        // Left Synchronous
        | ((_, (Imp (A, B))::[]), (Passive, R)) -> // Use ImpL
            let subproofsA = sp_pr ((delta, []), (Active, A))
            match subproofsA with
            | Some (inv_proofA, proofA) ->
                let proofB =
                    match Map.tryFind (Imp (A, B)) proof_refs with
                    | Some proof_A_imp_B -> ImpE (proof_A_imp_B, proofA)
                    | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula (Imp (A, B)))
                let subproofsR = sp (Map.add B proofB proof_refs) ((delta, [B]), (Passive, R))
                match subproofsR with
                | Some (inv_proofR, proofR) ->
                    Some (ImpL (inv_proofA, inv_proofR), proofR)
                | None -> None
            | None -> None
        | ((_, (Con (A, B))::[]), (Passive, R)) -> // Use ConL1 & ConL2
            printfn "Trying to use: ConL1"

            let (proof_refs_with_A, proof_refs_with_B) =
                match Map.tryFind (Con (A, B)) proof_refs with
                | Some proof -> (Map.add A (ConE1 proof) proof_refs, Map.add B (ConE2 proof) proof_refs)
                | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula (Con (A, B)))

            match sp proof_refs_with_A ((delta, [A]), (Passive, R)) with
            | Some (inv_proof, proof) -> Some (ConL1 inv_proof, proof)
            | None ->
                printfn "Trying to use: ConL2"
                match sp proof_refs_with_B ((delta, [B]), (Passive, R)) with
                | Some (inv_proof, proof) -> Some (ConL2 inv_proof, proof)
                | None -> None
        | ((_, (Dis _)::[]), (Passive, R)) | ((_, (Bot)::[]), (Passive, R)) -> // Use BlurL
            printfn "Trying to use: BlurL"
            match (searchProcedureWithProof depth proof_refs ((delta, omega), Asynchronous, (suc_tp, f))) with
            | Some (inv_proof, proof) -> Some (BlurL inv_proof, proof)
            | None -> None
        // Right Synchronous
        | ((_, []), (Active, Dis (A, B))) -> // Use DisR1 & DisR2
            printfn "Trying to use: DisR1"
            // Two choices DisR1 or DisR2
            // Try DisR1
            match sp_pr ((delta, []), (Active, A)) with
            | Some (inv_proof, proof) -> Some (DisR1 inv_proof, DisI1 (proof, B))
            | None -> // Try DisR2
                printfn "Trying to use: DisR2"
                match sp_pr ((delta, []), (Active, B)) with
                | Some (inv_proof, proof) -> Some (DisR2 inv_proof, DisI2 (A, proof))
                | None -> None
        | ((_, []), (Active, Imp _)) | ((_, []), (Active, Pred _)) -> // Use BlurR
            printfn "Trying to use: BlurR"
            match (searchProcedureWithProof depth proof_refs ((delta, omega), Asynchronous, (suc_tp, f))) with
            | Some (inv_proof, proof) -> Some (BlurR inv_proof, proof)
            | None -> None
        | _ ->
            printfn "None of the cases matched in searchProcedureWithProof for %s ; %s =s=> %s" (String.concat ", " (List.map ppFormula delta)) (String.concat ", " (List.map ppFormula omega)) (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))
            None

        // | ((_, []), (Passive, R)) -> // Right/Left synchronous
        //     // "Guess an inference rule to reduce the goal." p. 72
        //     // tryRightSynchronous
        //     match R with
        //     // Does one of the right synchronous ones match?
        //     | Dis (A, B) ->
        //         printfn "Trying to use: DisR1"
        //         // Two choices DisR1 or DisR2
        //         // Try DisR1
        //         match sp_pr ((delta, []), (Active, A)) with
        //         | Some (inv_proof, proof) -> Some (DisR1 inv_proof, DisI1 (proof, B))
        //         | None -> // Try DisR2
        //             printfn "Trying to use: DisR2"
        //             match sp_pr ((delta, []), (Active, B)) with
        //             | Some (inv_proof, proof) -> Some (DisR2 inv_proof, DisI2 (A, proof))
        //             | None -> None
        //     | _ -> 
        //         match prem with
        //         // Does one of the left synchronous ones match?
        //         | Imp (A, B) ->
        //             let subproofsA = sp_pr ((delta, []), (Active, A))
        //             match subproofsA with
        //             | Some (inv_proofA, proofA) ->
        //                 let proofB =
        //                     match Map.tryFind (Imp (A, B)) proof_refs with
        //                     | Some proof_A_imp_B -> ImpE (proof_A_imp_B, proofA)
        //                     | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula prem)
        //                 let subproofsR = sp (Map.add B proofB proof_refs) ((delta, [B]), (Passive, R))
        //                 match subproofsR with
        //                 | Some (inv_proofR, proofR) ->
        //                     Some (ImpL (inv_proofA, inv_proofR), proofR)
        //                 | None -> None
        //             | None -> None
        //         | _ -> None
        // | _ -> failwithf "None of the cases matched in searchProcedureWithProof for %s ; %s =s=> %s" (String.concat ", " (List.map ppFormula delta)) (String.concat ", " (List.map ppFormula omega)) (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))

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
            match searchProcedureWithProof cur_depth proof_refs (([], omega), Asynchronous, (Active, succedent)) with
            | None -> helper (cur_depth + 1)
            | res -> res
    helper 10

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
    | NegR of FocusedProof
    | RR of FocusedProof
    // | PBCR of FocusedProof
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
    | NegL of FocusedProof * FocusedProof
    // Initial sequents
    | Init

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

let ppRuleSeq rule_str (((delta, omega), (suc_tp, f)) : FocusedSequent) =
    // printfn "Trying to use rule %s on %s ; %s ==> %s" rule_str (if delta.Length > 0 then String.concat ", " (List.map ppFormula delta) else "*") (if omega.Length > 0 then String.concat ", " (List.map ppFormula omega) else "*") (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))
    ()

let ourprintfn s =
    // printfn s
    ()

let rec searchProcedureWithProof sequents_already_tried depth proof_refs ((delta, omega), (suc_tp, f)) : (FocusedProof * Proof) option =
    // SEQUENT BASED CUT-OFF HEURISTIC
    //if false then
    if Set.contains ((delta, omega), (suc_tp, f)) sequents_already_tried then
        ourprintfn "SEQUENT BASED CUT-OFF HEURISTIC"
        None
    else
        let sequents_already_tried = Set.add ((delta, omega), (suc_tp, f)) sequents_already_tried
    // END OF SEQUENT BASED CUT-OFF HEURISTIC


        let seq = ((delta, omega), (suc_tp, f))
        let sp_pr = searchProcedureWithProof sequents_already_tried (depth-1) proof_refs
        let sp = searchProcedureWithProof sequents_already_tried (depth-1)
        if depth <= 0 then None
        else
        match ((delta, omega), (suc_tp, f)) with
        | ((_, []), (Passive, P)) when List.contains P delta ->
            ppRuleSeq "Init" seq
            match Map.tryFind P proof_refs with
            | Some proof -> Some (Init, proof)
            | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula P)
        | ((prems, []), (Passive, R)) ->
            // "Guess an inference rule to reduce the goal." p. 72
            // tryRightSynchronous
            match R with
            // Does one of the right synchronous ones match?
            | Dis (A, B) ->
                ppRuleSeq "DisR1" seq
                // Two choices DisR1 or DisR2
                // Try DisR1
                match sp_pr ((delta, []), (Active, A)) with
                | Some (inv_proof, proof) -> Some (DisR1 inv_proof, DisI1 (proof, B))
                | None -> // Try DisR2
                    ppRuleSeq "DisR2" seq
                    match sp_pr ((delta, []), (Active, B)) with
                    | Some (inv_proof, proof) -> Some (DisR2 inv_proof, DisI2 (A, proof))
                    | None -> None
            | _ -> // Here we are implementing the left synchronous rule. (Possibly slightly different form the notes) Where we check if any of the premises in Delta are implications and try to prove it from one of them.
                let tryPrem prem =
                    match prem with
                    (*
                        // Does one of the left synchronous ones match?
                        // | Neg A -> // Try to do negation elimination
                        //     let subproofsA = sp_pr ((delta, []), (Active, A))
                        //     match subproofsA with
                        //     | Some (inv_proofA, proofA) ->
                        //         let proofB =
                        //             match Map.tryFind (Neg A) proof_refs with
                        //             | Some proof_neg_A ->
                        //                 let proof_A_imp_bot = negToImpBot A proof_neg_A
                        //                 ImpE (proof_A_imp_bot, proofA)
                        //             | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula prem)
                        //         let subproofsR = sp (Map.add Bot proofB proof_refs) ((delta, [Bot]), (Passive, R))
                        //         match subproofsR with
                        //         | Some (inv_proofR, proofR) ->
                        //             Some (ImpL (inv_proofA, inv_proofR), proofR)
                        //         | None -> None
                        //     | None -> None

                            // Gamma, ~A |- A => Bot, Gamma |- A, ImpE, Bot

                            // ppRuleSeq "ImpL" seq
                            // let subproofsA = sp_pr ((delta, []), (Active, A))
                            // match subproofsA with
                            // | Some (inv_proofA, proofA) ->
                            //     let proofB =
                            //         match Map.tryFind (Imp (A, Bot)) proof_refs with
                            //         | Some proof_A_imp_B -> ImpE (proof_A_imp_B, proofA)
                            //         | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula prem)
                            //     let subproofsR = sp (Map.add Bot proofB proof_refs) ((delta, [Bot]), (Passive, R))
                            //     match subproofsR with
                            //     | Some (inv_proofR, proofR) ->
                            //         Some (ImpL (inv_proofA, inv_proofR), proofR)
                            //     | None -> None
                            // | None -> None
                        *)
                    | Neg A ->
                        ppRuleSeq "NegL" seq
                        let subproofsA = sp_pr ((delta, []), (Active, A))
                        match subproofsA with
                        | Some (inv_proofA, proofA) ->
                            let proofBot =
                                match Map.tryFind (Neg A) proof_refs with
                                | Some proof_neg_A -> NegE (proofA, proof_neg_A)
                                | None -> failwithf "Proof of negation %s was not in proof_refs" (ppFormula prem)
                            // Is bot already in delta?
                            let subproofsR =
                                if false then
                                // if Map.containsKey Bot proof_refs then
                                    ourprintfn "CUT-OFF HEURISTIC NegL"
                                    None // CUT-OFF HEURISTIC
                                else sp (Map.add Bot proofBot proof_refs) ((delta, [Bot]), (Passive, R))
                            match subproofsR with
                            | Some (inv_proofR, proofR) ->
                                Some (NegL (inv_proofA, inv_proofR), proofR)
                            | None -> None
                        | None -> None

                    | Imp (A, B) ->
                        ppRuleSeq "ImpL" seq
                        let subproofsA = sp_pr ((delta, []), (Active, A))
                        match subproofsA with
                        | Some (inv_proofA, proofA) ->
                            let proofB =
                                match Map.tryFind (Imp (A, B)) proof_refs with
                                | Some proof_A_imp_B -> ImpE (proof_A_imp_B, proofA)
                                | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula prem)
                            // Is B already in delta?
                            let subproofsR =
                                if false then
                                // if Map.containsKey B proof_refs then
                                    ourprintfn "CUT-OFF HEURISTIC ImpL"
                                    None // CUT-OFF HEURISTIC
                                else sp (Map.add B proofB proof_refs) ((delta, [B]), (Passive, R))
                            match subproofsR with
                            | Some (inv_proofR, proofR) ->
                                Some (ImpL (inv_proofA, inv_proofR), proofR)
                            | None -> None
                        | None -> None
                    | _ -> None
                let rec tryPrems = function
                    | [] -> None
                    | prem::prems ->
                        match tryPrem prem with
                        | Some res -> Some res
                        | None -> tryPrems prems
                tryPrems prems
                    
        | ((_, _), (Active, _)) ->
            // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
            // The unique applicable rules will be one of the right asynchronous ones.
            match f with
            | Con (A, B) ->
                ppRuleSeq "ConR" seq
                let A_subproofs = sp_pr ((delta, omega), (Active, A))
                let B_subproofs = sp_pr ((delta, omega), (Active, B))
                match (A_subproofs, B_subproofs) with
                | (Some (inv_proofA, proofA), Some (inv_proofB, proofB)) ->
                    Some (ConR (inv_proofA, inv_proofB), ConI (proofA, proofB))
                | _ -> None
            | Top ->
                ppRuleSeq "TopR" seq
                Some (TopR, TopI)
            | Neg A -> // NO CUT-OFF HEURISTIC?
                ppRuleSeq "NegR" seq
                let boti_assump_name = pickFreeAssumptionNameInProofRefs proof_refs "A_assump"
                let Bot_subproofs = sp (Map.add A (Assumption boti_assump_name) proof_refs) ((delta, A::omega), (Active, Bot))
                match Bot_subproofs with
                | Some (inv_proofBot, proofBot) ->
                    Some (NegR inv_proofBot, NegI ((boti_assump_name, A), proofBot))
                | None -> None

            | Imp (A, B) -> // NO CUT-OFF HEURISTIC?
                ppRuleSeq "ImpR" seq
                let imp_assump_name = pickFreeAssumptionNameInProofRefs proof_refs "imp_assump"
                let B_subproofs = sp (Map.add A (Assumption imp_assump_name) proof_refs) ((delta, A::omega), (Active, B))
                match B_subproofs with
                | Some (inv_proofB, proofB) ->
                    Some (ImpR inv_proofB, ImpI ((imp_assump_name, A), proofB))
                | None -> None
            | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
            | _ ->
                ppRuleSeq "RR" seq
                match sp_pr ((delta, omega), (Passive, f)) with // RR rule
                | Some (inv_proof, proof) -> Some (RR inv_proof, proof)
                | None -> None
        | ((_, prem::prems), (Passive, _)) ->
            // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
            // The unique applicable rules will be one of the left asynchronous ones.
            match prem with
            | Con (A, B) ->
                ppRuleSeq "ConL" seq
                let omega' = B::A::prems
                // if (Map.containsKey A proof_refs) && (Map.containsKey B proof_refs) then
                //     ourprintfn "CUT-OFF HEURISTIC ConL A and B"
                //     None // CUT-OFF HEURISTIC
                // else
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
                ppRuleSeq "TopL" seq
                match sp_pr ((delta, prems), (suc_tp, f)) with
                | Some (inv_proof, proof) -> Some (TopL inv_proof, proof)
                | None -> None
            | Dis (A, B) ->
                ppRuleSeq "DisL" seq
                // if Map.containsKey A proof_refs then
                //     ourprintfn "CUT-OFF HEURISTIC DisL A"
                //     None // CUT-OFF HEURISTIC
                // elif Map.containsKey B proof_refs then
                //     ourprintfn "CUT-OFF HEURISTIC DisL B"
                //     None // CUT-OFF HEURISTIC
                // else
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
                ppRuleSeq "BotL" seq
                let bot_proof =
                    match Map.tryFind prem proof_refs with
                    | Some proof -> proof
                    | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
                Some (BotL, BotE (bot_proof, f))
            | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
            | L ->
                ppRuleSeq "LL" seq
                match sp_pr ((L::delta, prems), (suc_tp, f)) with
                | Some (inv_proof, proof) -> Some (LL inv_proof, proof)
                | None -> None
        // | _ -> failwithf "None of the cases matched in searchProcedureWithProof for %s ; %s ==> %s" (String.concat ", " (List.map ppFormula delta)) (String.concat ", " (List.map ppFormula omega)) (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))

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
            //printfn "GOT OVER MAX DEPTH"
            None
        else
            match searchProcedureWithProof Set.empty cur_depth proof_refs (([], omega), (Active, succedent)) with
            | None ->
                helper (cur_depth + 1)
            | res -> res
    helper 10

// Strong Glivenko
let iterativeDeepeningWithProofClassical max_depth (proof_refs : Map<Formula, Proof>) (succedent : Formula) : Proof =
    let dblneg_succedent = Neg (Neg succedent) //Imp (Imp (succedent, Bot), Bot)
    match iterativeDeepeningWithProof max_depth proof_refs dblneg_succedent with
    | Some (_, dbl_neg_proof) -> DblNegE succedent dbl_neg_proof //dbl_neg_proof 
    | None -> failwith "Classical proof search failed!"

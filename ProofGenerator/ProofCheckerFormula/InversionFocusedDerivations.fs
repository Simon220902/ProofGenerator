module InversionFocusedDerivations

open ProofSyntax

(*
The system presented in ATP chapter 4.1
*)

type SuccedentType = Active | Passive
//               PassiveAssumptions ; ActiveAssumptions ==> Active (Formula?) ; Passive (Formula?)
type FocusedSequent = (Set<Formula> * List<Formula>) * (SuccedentType * Formula)

exception MaxProofDepth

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
    // printfn "Trying to use rule %s on %s ; %s ==> %s" rule_str (if (Set.count delta) > 0 then String.concat ", " (Set.map ppFormula delta) else "*") (if omega.Length > 0 then String.concat ", " (List.map ppFormula omega) else "*") (sprintf (match suc_tp with Active -> "%s ; *" | Passive -> "* ; %s") (ppFormula f))
    ()

let ourprintfn s =
    // printfn "%s" s
    ()

type GeneratorResult = Found of (FocusedProof * Proof) | CutOff | MaxDepth

let rec searchProcedureWithProof sequents_already_tried depth proof_refs ((delta : Set<Formula>, omega), (suc_tp, f)) : GeneratorResult =
    // SEQUENT BASED CUT-OFF HEURISTIC
    if depth <= 0 then MaxDepth
    else
    //elif Set.contains ((delta, omega), (suc_tp, f)) sequents_already_tried then
        match Map.tryFind f sequents_already_tried with
        | Some a when Set.contains ((delta, omega), (suc_tp)) a ->
            ourprintfn "SEQUENT BASED CUT-OFF HEURISTIC"
            CutOff
        | _ ->
            let sequents_already_tried = 
                match Map.tryFind f sequents_already_tried with
                | Some a -> Map.add f (Set.add ((delta, omega), suc_tp) a) sequents_already_tried
                | None   -> Map.add f (Set.singleton ((delta, omega), suc_tp)) sequents_already_tried
            //let sequents_already_tried = Set.add ((delta, omega), (suc_tp, f)) sequents_already_tried
        // END OF SEQUENT BASED CUT-OFF HEURISTIC
            let seq = ((delta, omega), (suc_tp, f))
            let sp_pr = searchProcedureWithProof sequents_already_tried (depth-1) proof_refs
            let sp = searchProcedureWithProof sequents_already_tried (depth-1)
            match ((delta, omega), (suc_tp, f)) with
            | ((_, []), (Passive, P)) when Set.contains P delta ->
                ppRuleSeq "Init" seq
                match Map.tryFind P proof_refs with
                | Some proof -> Found (Init, proof)
                | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula P)
            | ((prems, []), (Passive, R)) ->
                // "Guess an inference rule to reduce the goal." p. 72
                // tryRightSynchronous
                let tryPrem prem =
                    ourprintfn (sprintf "TRYING NEW PREM: %s" (ppFormula prem))
                    match prem with
                    | Neg A ->
                        ppRuleSeq "NegL" seq    
                        let subproofsA = sp_pr ((delta, []), (Active, A))
                        match subproofsA with
                        | Found (inv_proofA, proofA) ->
                            let proofBot =
                                match Map.tryFind (Neg A) proof_refs with
                                | Some proof_neg_A -> NegE (proofA, proof_neg_A)
                                | None -> failwithf "Proof of negation %s was not in proof_refs" (ppFormula prem)
                            // Is bot already in delta?
                            let subproofsR =
                                if Map.containsKey Bot proof_refs then
                                    ourprintfn "CUT-OFF HEURISTIC NegL"
                                    CutOff // CUT-OFF HEURISTIC
                                else sp (Map.add Bot proofBot proof_refs) ((delta, [Bot]), (Passive, R))
                                // sp (Map.add Bot proofBot proof_refs) ((delta, [Bot]), (Passive, R))
                            match subproofsR with
                            | Found (inv_proofR, proofR) ->
                                Found (NegL (inv_proofA, inv_proofR), proofR)
                            | res -> res
                        | res -> res

                    | Imp (A, B) ->
                        ppRuleSeq "ImpL" seq
                        let subproofsA = sp_pr ((delta, []), (Active, A))
                        match subproofsA with
                        | Found (inv_proofA, proofA) ->
                            let proofB =
                                match Map.tryFind (Imp (A, B)) proof_refs with
                                | Some proof_A_imp_B -> ImpE (proof_A_imp_B, proofA)
                                | None -> failwithf "Proof of implication %s was not in proof_refs" (ppFormula prem)
                            // Is B already in delta?
                            let subproofsR =
                                if Map.containsKey B proof_refs then
                                    ourprintfn "CUT-OFF HEURISTIC ImpL"
                                    CutOff // CUT-OFF HEURISTIC
                                else sp (Map.add B proofB proof_refs) ((delta, [B]), (Passive, R))
                                // sp (Map.add B proofB proof_refs) ((delta, [B]), (Passive, R))
                            match subproofsR with
                            | Found (inv_proofR, proofR) ->
                                Found (ImpL (inv_proofA, inv_proofR), proofR)
                            | res -> res
                        | res -> res
                    | _ -> CutOff
                let rec tryPrems hit_max_depth = function
                    | [] -> if hit_max_depth then MaxDepth else CutOff
                    | prem::prems ->
                        match tryPrem prem with
                        | Found res -> Found res
                        | CutOff    -> tryPrems hit_max_depth prems
                        | MaxDepth  -> tryPrems true prems
                match R with
                // Does one of the right synchronous ones match?
                | Dis (A, B) ->
                    ppRuleSeq "DisR1" seq
                    // Two choices DisR1 or DisR2
                    // Try DisR1
                    match sp_pr ((delta, []), (Active, A)) with
                    | Found (inv_proof, proof) -> Found (DisR1 inv_proof, DisI1 (proof, B))
                    | res1 -> // Try DisR2
                        ppRuleSeq "DisR2" seq
                        match sp_pr ((delta, []), (Active, B)) with
                        | Found (inv_proof, proof) -> Found (DisR2 inv_proof, DisI2 (A, proof))
                        | res2 -> tryPrems (res1 = MaxDepth || res2 = MaxDepth) (prems|> Set.toList)// if res1 = MaxDepth then MaxDepth else res2
                | _ -> // Here we are implementing the left synchronous rule. (Possibly slightly different form the notes) Where we check if any of the premises in Delta are implications and try to prove it from one of them.
                    tryPrems false (prems|> Set.toList)
            | ((_, _), (Active, _)) ->
                // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
                // The unique applicable rules will be one of the right asynchronous ones.
                match f with
                | Con (A, B) ->
                    ppRuleSeq "ConR" seq
                    let A_subproofs = sp_pr ((delta, omega), (Active, A))
                    let B_subproofs = sp_pr ((delta, omega), (Active, B))
                    match (A_subproofs, B_subproofs) with
                    | (Found (inv_proofA, proofA), Found (inv_proofB, proofB)) ->
                        Found (ConR (inv_proofA, inv_proofB), ConI (proofA, proofB))
                    | (res1, res2) -> if res1 = MaxDepth || res2 = MaxDepth then MaxDepth else CutOff 
                | Top ->
                    ppRuleSeq "TopR" seq
                    Found (TopR, TopI)
                | Neg A -> //when not((Map.containsKey A proof_refs)) -> // NO CUT-OFF HEURISTIC?
                    ppRuleSeq "NegR" seq
                    let boti_assump_name = pickFreeAssumptionNameInProofRefs proof_refs "A_assump"
                    let Bot_subproofs = sp (Map.add A (Assumption boti_assump_name) proof_refs) ((delta, A::omega), (Active, Bot))
                    match Bot_subproofs with
                    | Found (inv_proofBot, proofBot) ->
                        Found (NegR inv_proofBot, NegI ((boti_assump_name, A), proofBot))
                    | res -> res

                | Imp (A, B) -> // NO CUT-OFF HEURISTIC?
                    ppRuleSeq "ImpR" seq
                    let imp_assump_name = pickFreeAssumptionNameInProofRefs proof_refs "imp_assump"
                    let B_subproofs = sp (Map.add A (Assumption imp_assump_name) proof_refs) ((delta, A::omega), (Active, B))
                    match B_subproofs with
                    | Found (inv_proofB, proofB) ->
                        Found (ImpR inv_proofB, ImpI ((imp_assump_name, A), proofB))
                    | res -> res
                | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
                | _ ->
                    ppRuleSeq "RR" seq
                    match sp_pr ((delta, omega), (Passive, f)) with // RR rule
                    | Found (inv_proof, proof) -> Found (RR inv_proof, proof)
                    | res -> res
            | ((_, prem::prems), (Passive, _)) ->
                // "Use the unique applicable active rule and solve each of the subgoals recursively applying the procedure." p. 72
                // The unique applicable rules will be one of the left asynchronous ones.
                match prem with
                | Con (A, B) when not((Map.containsKey A proof_refs) && (Map.containsKey B proof_refs)) -> // CUT-OFF HEURISTIC
                    ppRuleSeq "ConL" seq
                    let omega' = B::A::prems
                    let proof_refs' =
                        match Map.tryFind prem proof_refs with
                        | Some proof ->
                            Map.add A (ConE1 proof) proof_refs
                            |> Map.add B (ConE2 proof)
                        | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
                    match sp proof_refs' ((delta, omega'), (suc_tp, f)) with
                    | Found (inv_proof, proof) -> Found (ConL inv_proof, proof)
                    | res -> res
                | Top ->
                    ppRuleSeq "TopL" seq
                    match sp_pr ((delta, prems), (suc_tp, f)) with
                    | Found (inv_proof, proof) -> Found (TopL inv_proof, proof)
                    | res -> res
                | Dis (A, B) when not (Map.containsKey A proof_refs ||  Map.containsKey B proof_refs) -> // CUT-OFF HEURISTIC
                    ppRuleSeq "DisL" seq
                    let dis_proof =
                        match Map.tryFind prem proof_refs with
                        | Some proof -> proof
                        | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
                    let assumpA = pickFreeAssumptionNameInProofRefs proof_refs "assump_dis_e_A"
                    let assumpB = pickFreeAssumptionNameInProofRefs proof_refs "assump_dis_e_B"
                    let omega1 = A::prems
                    let omega2 = B::prems
                    match sp (Map.add A (Assumption assumpA) proof_refs) ((delta, omega1), (suc_tp, f)) with
                    | Found (inv_proof1, proof1) ->
                        match sp (Map.add B (Assumption assumpB) proof_refs) ((delta, omega2), (suc_tp, f)) with
                        | Found (inv_proof2, proof2) ->
                            Found (DisL (inv_proof1, inv_proof2), DisE (dis_proof, (assumpA, proof1), (assumpB, proof2)))
                        | res -> res
                    | res -> res
                | Bot ->
                    ppRuleSeq "BotL" seq
                    let bot_proof =
                        match Map.tryFind prem proof_refs with
                        | Some proof -> proof
                        | None -> failwithf "%s was not in already recorded proofs/premises." (ppFormula prem)
                    Found (BotL, BotE (bot_proof, f))
                | Exi _ | All _ -> failwithf "Only expecting propositional rules but got %s" (ppFormula f)
                | L ->
                    ppRuleSeq "LL" seq
                    match sp_pr ((Set.add L delta, prems), (suc_tp, f)) with
                    | Found (inv_proof, proof) -> Found (LL inv_proof, proof)
                    | res -> res

(*
"In order to prove a sequent Gamma ==> A, we initialize our inversion-based procedure with the sequent
* ; Gamma ==> A ; *" on p. 65
*)

let iterativeDeepeningWithProof max_depth (proof_refs : Map<Formula, Proof>) (succedent : Formula) =
    let omega =
        Map.toList proof_refs
        |> List.map fst
    let rec helper cur_depth =
        match searchProcedureWithProof Map.empty cur_depth proof_refs ((Set.empty, omega), (Active, succedent)) with
        | CutOff -> None
        | MaxDepth -> 
            if cur_depth >= max_depth then failwithf "Could not prove this before max depth (%i): %s |- %s" max_depth (String.concat ", " (List.map ppFormula omega)) (ppFormula succedent)
            else helper (cur_depth + 1)
        | Found (_, proof) -> Some proof
    helper (min 10 max_depth)

// Strong Glivenko
let iterativeDeepeningWithProofClassical max_depth (proof_refs : Map<Formula, Proof>) (succedent : Formula) : Proof option =
    let dblneg_succedent = Neg (Neg succedent) //Imp (Imp (succedent, Bot), Bot)
    match iterativeDeepeningWithProof max_depth proof_refs dblneg_succedent with
    | Some dbl_neg_proof -> Some (DblNegE succedent dbl_neg_proof) //dbl_neg_proof 
    | None -> None

module LICSProofConstructor

open ProofSyntax
open ProofUtilityFunctions
open NewNameFunctions
open TruthTable
open ProofMacros

let constructProofLICS (proof_refs : Map<Formula, Proof>) (succedent : Formula) : Proof option =
    let pred_names =
        List.fold (fun pred_names formula ->
           extractSignature formula |> snd
           |> Map.toList 
           |> Set.ofList
           |> Set.filter (fun (name, (pf_type, _)) -> pf_type = None)
           |> Set.map (fun (name, _) -> name)
           |> Set.union pred_names 
        ) Set.empty (succedent :: (Map.toList proof_refs |> List.map fst))
        |> Set.toList
    
    let newAssumptionName = makeAssumptionCreatorFun (Map.toList proof_refs |> List.map snd) "AssumptionLICSProofGen"

    let implication = 
        Map.fold (fun implication f _ ->
            Imp (f, implication)
        ) succedent proof_refs
    
    // p1, p2, ..., pn |- phi
    let rec proveTautology (active_assumptions : Map<Formula,Proof>) succedent : Proof option =
        let pt = proveTautology active_assumptions 
        let pnt = proveNegTautology active_assumptions 
        match succedent with
        | Top -> Some TopI
        | Pred _ -> Map.tryFind succedent active_assumptions
        | Bot -> None
        | Neg f -> pnt f
        | Con (f1, f2) ->
            match (pt f1, pt f2) with
            | (Some p1, Some p2) -> Some (ConI (p1, p2))
            | _ -> None
        | Dis (f1, f2) ->
            match pt f1 with
            | Some p1 -> Some (DisI1 (p1, f2))
            | None ->
                match pt f2 with
                | Some p2 -> Some (DisI2 (f1, p2))
                | None -> None
        | Imp (f1, f2) ->
            match pnt f1 with
            | Some np1 -> Some (disToImp f1 f2 (DisI1 (np1, f2)))
            | None ->
                match pt f2 with
                | Some p2 -> Some (disToImp f1 f2 (DisI2 (Neg f1, p2)))
                | None -> None
        | _ -> failwithf "Only expecting propositinal fragment but got %s as goal" (ppFormula succedent)
    // p1, p2, ..., pn |- ~ phi
    and proveNegTautology (active_assumptions : Map<Formula,Proof>) unnegated_succedent : Proof option =
        let pt = proveTautology active_assumptions
        let pnt = proveNegTautology active_assumptions 
        match unnegated_succedent with
        | Top -> None
        | Bot -> Some (NegI (("bot", Bot), Assumption "bot"))
        | Pred _ -> Map.tryFind (Neg unnegated_succedent) active_assumptions
        | Neg f ->
            match pt f with
            | Some p -> Some (DblNegI f p)
            | None -> None
        | Con (f1, f2) -> // |- ~(f1 /\ f2) <=> ~f1 \/ ~f2
            match pnt f1 with
            | Some np1 -> Some (DeMorgansLawNegConBackward f1 f2 (DisI1 (np1, Neg f2)))
            | None ->
                match pnt f2 with
                | Some np2 -> Some (DeMorgansLawNegConBackward f1 f2 (DisI2 (Neg f1, np2)))
                | None -> None
        | Dis (f1, f2) -> // |- ~(f1 \/ f2) <=> ~f1 /\ ~f2
            match (pnt f1, pnt f2) with
            | (Some np1, Some np2) -> Some (DeMorgansLawNegDisBackward f1 f2 (ConI (np1, np2)))
            | _ -> None
        | Imp (f1, f2) -> // |- ~(~f1 \/ f2) <=> ~~f1 /\ ~f2
            match (pt f1, pnt f2) with
            | (Some p1, Some np2) ->
                let neg_dis_proof = (DeMorgansLawNegDisBackward (Neg f1) f2 (ConI (DblNegI f1 p1, np2))) // this is ~~f1 /\ ~f2 |- ~(~f1 \/ f2)
                let imp_assump = newAssumptionName ()
                let bot_proof = NegE (impToDis f1 f2 (Assumption imp_assump), neg_dis_proof)
                Some (NegI ((imp_assump, Imp (f1, f2)), bot_proof))
            | _ -> None
        | _ -> failwithf "Only expecting propositinal fragment but got %s as goal" (ppFormula succedent)

    let rec proveTautologyLEMIntroducer pred_names active_assumptions =
        match pred_names with
        | [] -> proveTautology active_assumptions implication
        | pred_name :: rst_pred_names ->
            let assump_name1 = newAssumptionName ()
            let assump_name2 = newAssumptionName ()
            let active_assumptions1 = Map.add (Pred (pred_name, []))       (Assumption assump_name1) active_assumptions
            let active_assumptions2 = Map.add (Neg (Pred (pred_name, []))) (Assumption assump_name2) active_assumptions
            match proveTautologyLEMIntroducer rst_pred_names active_assumptions1 with
            | Some proof1 ->
                match proveTautologyLEMIntroducer rst_pred_names active_assumptions2 with
                | Some proof2 ->
                    Some (DisE (LEM (Pred (pred_name, [])), (assump_name1, proof1), (assump_name2, proof2)))
                | None -> None
            | None -> None
    // if validFormula implication |> Option.isNone then
    let res = // TODO: SHOULD WE REALLY RELY ON validFormula?
        proveTautologyLEMIntroducer pred_names Map.empty
        |> 
        Option.map (fun proof ->
            Map.foldBack (fun _ p proof_res ->
                ImpE (proof_res, p)
            ) proof_refs proof
        )
    in res
    // else None
module LICSProofConstructor

open ProofSyntax
open ProofUtilityFunctions
open NewNameFunctions
open TruthTable
open ProofMacros

let constructProofLICS (proof_refs : Map<Formula, Proof>) (succedent : Formula) : Proof option =
    let pred_names =
        List.fold (fun pred_names formula ->
           extractPredFunArities formula
           |> Map.toList 
           |> Set.ofList
           |> Set.filter (fun (name, (pf_type, _)) -> pf_type = PredType)
           |> Set.map (fun (name, _) -> name)
           |> Set.union pred_names 
        ) Set.empty (succedent :: (Map.toList proof_refs |> List.map fst))
        |> Set.toList
    
    let newAssumptionName = makeAssumptionCreatorFun (Map.toList proof_refs |> List.map snd) "AssumptionLICSProofGen"

    let implication = 
        Map.fold (fun implication f _ ->
            Imp (f, implication)
        ) succedent proof_refs

    let rec proveTautology' (active_assumptions : Map<Formula,Proof>) succedent : Proof option =
        let pt = proveTautology' active_assumptions 
        let pnt = proveNotTautology' active_assumptions 
        match succedent with
        | Top -> Some TopI
        | Pred _ | Neg (Pred _) -> Map.tryFind succedent active_assumptions
        | Bot -> None
        | Neg f -> pnt f // Call the one that proves the negation of formulas.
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
    // p1, p2, ..., pn |- phi
    // p1, p2, ..., pn |- ~ phi
    and proveNotTautology' (active_assumptions : Map<Formula,Proof>) unnegated_succedent : Proof option =
        let pt = proveTautology' active_assumptions
        let pnt = proveNotTautology' active_assumptions 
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
                let neg_dis_proof = (DeMorgansLawNegDisBackward f1 f2 (ConI (DblNegI f1 p1, np2))) // this is ~(~f1 \/ f2)
                Some (NegI (("imp_f1_f2", Imp (f1, f2)), NegE (impToDis f1 f2 (Assumption "imp_f1_f2"), neg_dis_proof)))
            | _ -> None
        | _ -> failwithf "Only expecting propositinal fragment but got %s as goal" (ppFormula succedent)

    // let rec proveTautology (active_assumptions : Map<Formula,Proof>) succedent = 
    //     let rec splitActiveAssumptions active_assumptions =
    //         let active_assumptions' =
    //             Map.fold (fun active_assumptions' f p ->
    //                 match f with
    //                 | Con (f1, f2) ->
    //                     active_assumptions'
    //                     |> Map.add f1 (ConE1 p)
    //                     |> Map.add f2 (ConE2 p)
    //                 | Neg (Neg f) -> 
    //                     active_assumptions'
    //                     |> Map.add f (DblNegE f p)
    //                 | Neg Top ->
    //                     active_assumptions'
    //                     |> Map.add Bot (NegE (TopI, p))
    //                 // | Imp (f1, f2) ->
    //                 //     match Map.tryFind f1 active_assumptions' with
    //                 //     | Some proof -> 
    //                 //         active_assumptions'
    //                 //         |> Map.add f2 (ImpE (p, proof))
    //                 //     | None -> active_assumptions'
    //                 | _ -> active_assumptions'
    //             ) active_assumptions active_assumptions

    //         if active_assumptions' <> active_assumptions then splitActiveAssumptions active_assumptions'
    //         else active_assumptions
    //     let active_assumptions = splitActiveAssumptions active_assumptions
    //     match Map.tryFind succedent active_assumptions with
    //     | Some proof -> Some proof
    //     | None -> 
    //         match succedent with
    //         | Top -> Some TopI
    //         | Neg f -> 
    //             let negi_assump = newAssumptionName ()
    //             proveTautology (Map.add f (Assumption negi_assump) active_assumptions) Bot
    //             |> Option.map (fun p -> NegI ((negi_assump, f), p))
    //         | Con (f1, f2) ->
    //             match proveTautology active_assumptions f1, proveTautology active_assumptions f2 with
    //             | Some proof1, Some proof2 -> Some (ConI (proof1, proof2))
    //             | _ -> None
    //         | Dis (f1, f2) -> 
    //             match proveTautology active_assumptions f1 with
    //             | Some proof -> Some (DisI1 (proof, f2))
    //             | None ->
    //                 match proveTautology active_assumptions f2 with
    //                 | Some proof -> Some (DisI2 (f1, proof))
    //                 | None -> None
    //         | Imp (f1, f2) ->
    //             let imp_intro_assump = newAssumptionName ()
    //             proveTautology (Map.add f1 (Assumption imp_intro_assump) active_assumptions) f2
    //             |> Option.map (fun p -> ImpI ((imp_intro_assump, f1), p))
    //         | Bot 
    //         | Pred (_, []) ->
    //             let proof_opt =
    //                 Map.fold (fun proof_opt f1 proof1 ->
    //                     if f1 = Bot then Some proof1
    //                     else    
    //                         Map.fold (fun proof_opt f2 proof2 ->
    //                             if Neg f1 = f2 then
    //                                 Some (NegE (proof1, proof2))
    //                             else proof_opt    
    //                         ) proof_opt active_assumptions
    //                 ) None active_assumptions
    //             match proof_opt with
    //             | Some proof when succedent = Bot -> Some proof
    //             | Some proof -> Some (BotE (proof, succedent))
    //             | None -> None
                
    //         | _ -> failwithf "Only expecting propositinal fragment but got %s as goal" (ppFormula succedent)

    let rec proveTautologyLEMIntroducer pred_names active_assumptions =
        match pred_names with
        | [] -> proveTautology' active_assumptions implication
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
    if validFormula implication |> fst then
        proveTautologyLEMIntroducer pred_names Map.empty
        |> 
        Option.map (fun proof ->
            Map.foldBack (fun _ p proof_res ->
                ImpE (proof_res, p)
            ) proof_refs proof
        )
    else None
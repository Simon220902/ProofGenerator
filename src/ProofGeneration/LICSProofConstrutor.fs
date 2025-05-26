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

    let rec proveTautology (active_assumptions : Map<Formula,Proof>) succedent = 
        let rec splitActiveAssumptions active_assumptions =
            let active_assumptions' =
                Map.fold (fun active_assumptions' f p ->
                    match f with
                    | Con (f1, f2) ->
                        active_assumptions'
                        |> Map.add f1 (ConE1 p)
                        |> Map.add f2 (ConE2 p)
                    | Neg (Neg f) -> 
                        active_assumptions'
                        |> Map.add f (DblNegE f p)
                    | Neg Top ->
                        active_assumptions'
                        |> Map.add Bot (NegE (TopI, p))
                    // | Imp (f1, f2) ->
                    //     match Map.tryFind f1 active_assumptions' with
                    //     | Some proof -> 
                    //         active_assumptions'
                    //         |> Map.add f2 (ImpE (p, proof))
                    //     | None -> active_assumptions'
                    | _ -> active_assumptions'
                ) active_assumptions active_assumptions

            if active_assumptions' <> active_assumptions then splitActiveAssumptions active_assumptions'
            else active_assumptions
        let active_assumptions = splitActiveAssumptions active_assumptions
        match Map.tryFind succedent active_assumptions with
        | Some proof -> Some proof
        | None -> 
            match succedent with
            | Top -> Some TopI
            | Neg f -> 
                let negi_assump = newAssumptionName ()
                proveTautology (Map.add f (Assumption negi_assump) active_assumptions) Bot
                |> Option.map (fun p -> NegI ((negi_assump, f), p))
            | Con (f1, f2) ->
                match proveTautology active_assumptions f1, proveTautology active_assumptions f2 with
                | Some proof1, Some proof2 -> Some (ConI (proof1, proof2))
                | _ -> None
            | Dis (f1, f2) -> 
                match proveTautology active_assumptions f1 with
                | Some proof -> Some (DisI1 (proof, f2))
                | None ->
                    match proveTautology active_assumptions f2 with
                    | Some proof -> Some (DisI2 (f1, proof))
                    | None -> None
            | Imp (f1, f2) ->
                let imp_intro_assump = newAssumptionName ()
                proveTautology (Map.add f1 (Assumption imp_intro_assump) active_assumptions) f2
                |> Option.map (fun p -> ImpI ((imp_intro_assump, f1), p))
            | Bot 
            | Pred (_, []) ->
                let proof_opt =
                    Map.fold (fun proof_opt f1 proof1 ->
                        if f1 = Bot then Some proof1
                        else    
                            Map.fold (fun proof_opt f2 proof2 ->
                                if Neg f1 = f2 then
                                    Some (NegE (proof1, proof2))
                                else proof_opt    
                            ) proof_opt active_assumptions
                    ) None active_assumptions
                match proof_opt with
                | Some proof when succedent = Bot -> Some proof
                | Some proof -> Some (BotE (proof, succedent))
                | None -> None
                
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
    if validFormula implication |> fst then
        proveTautologyLEMIntroducer pred_names Map.empty
        |> 
        Option.map (fun proof ->
            Map.foldBack (fun _ p proof_res ->
                ImpE (proof_res, p)
            ) proof_refs proof
        )
    else None
module ProofNormalization

open ProofSyntax
let rec newName active_assumptions old_name =
    let new_name = old_name + "'"
    if Set.contains new_name active_assumptions 
    then newName active_assumptions new_name
    else new_name

// USING ATP Reduction rules: pp. 7-14
let rec usingAssumption assump_name proof : bool =
    let ra = usingAssumption assump_name
    match proof with
    | Assumption an -> an = assump_name
    | ConE1 p -> ra p
    | ConE2 p ->  ra p
    | ConI  (p1, p2) -> ra p1 || ra p2
    | DisE  (dis_p, (a1, p1), (a2, p2)) -> ra dis_p || ra p1 || ra p2
    | DisI1 (p1, f2) -> ra p1
    | DisI2 (f1, p2) -> ra p2
    | ImpE  (p1, p2) -> ra p1 || ra p2
    | ImpI  ((lhs_a, lhs_f), p) ->ra p
    | NegE  (p, neg_p) -> ra p || ra neg_p
    | NegI  ((a, f), p) -> ra p
    | BotE  (bot_p, f) -> ra bot_p
    | Cut   (p1, (a, f, p2)) -> ra p1 || ra p2
    | PBC   ((a_name, f), p) -> ra p 
    | ExiE  (a_name, p1, (v_name, p2)) -> ra p1 || ra p2
    | ExiI  (f, p, t, v_name) -> ra p
    | AllE  (p, t) -> ra p
    | AllI  ((v_name1, p), v_name2) -> ra p
    | TopI
    | EqI   _ -> false
    | EqE   ((f, v_name), p1, p2) -> ra p1 || ra p2

// let rec assumptionsUsed proof : Set<AssumpName> =
//     let au = assumptionsUsed
//     match proof with
//     | Assumption an -> Set.singleton
//     | EqE   (_, p1, p2)
//     | Cut   (p1, (_, _, p2))
//     | ExiE  (_, p1, (_, p2))
//     | NegE  (p1, p2)
//     | ImpE  (p1, p2)
//     | ConI  (p1, p2) -> Set.union (au p1) (au p2)
//     | DisE  (dis_p, (a1, p1), (a2, p2)) -> Set.unionMany [au dis_p; au p1; au p2]
//     | ConE1 p
//     | ConE2 p
//     | ExiI  (_, p, _, _)
//     | AllE  (p, _)
//     | AllI  ((_,p), _)
//     | ImpI  ((_, _), p)
//     | NegI  ((_, _), p)
//     | PBC   ((_, _), p)
//     | BotE  (p, _)
//     | DisI1 (p, _)
//     | DisI2 (_, p) -> au p
//     | TopI
//     | EqI   _ -> Set.empty

let rec alphaRenaming renamings active_assumptions proof =
    let ar = alphaRenaming renamings active_assumptions
    match proof with
    | Assumption a ->
        match Map.tryFind a renamings with
        | Some new_name -> Assumption new_name
        | None -> Assumption a
    | DisE  (dis_p, (a1, p1), (a2, p2)) ->
        let (a1', p1') =
            if Set.contains a1 active_assumptions then
                let a1' = newName active_assumptions a1
                (a1', alphaRenaming (Map.add a1 a1' renamings) (Set.add a1' active_assumptions) p1)
            else  (a1, alphaRenaming renamings (Set.add a1 active_assumptions) p1)
        let (a2', p2') =
            if Set.contains a2 active_assumptions then
                let a2' = newName active_assumptions a2
                (a2', alphaRenaming (Map.add a2 a2' renamings) (Set.add a2' active_assumptions) p2)
            else  (a2, alphaRenaming renamings (Set.add a2 active_assumptions) p2)
        DisE (ar dis_p, (a1', p1'), (a2', p2'))
    | ImpI  ((a, f), p) ->
        let (a', p') =
            if Set.contains a active_assumptions then
                let a' = newName active_assumptions a
                (a', alphaRenaming (Map.add a a' renamings) (Set.add a' active_assumptions) p)
            else (a, alphaRenaming renamings (Set.add a active_assumptions) p)
        ImpI  ((a', f), p')
    | NegI  ((a, f), p) ->
        let (a', p') =
            if Set.contains a active_assumptions then
                let a' = newName active_assumptions a
                (a', alphaRenaming (Map.add a a' renamings) (Set.add a' active_assumptions) p)
            else (a, alphaRenaming renamings (Set.add a active_assumptions) p)
        NegI  ((a', f), p')
    | Cut   (p1, (a2, f2, p2)) ->
        let (a2', p2') =
            if Set.contains a2 active_assumptions then
                let a2' = newName active_assumptions a2
                (a2', alphaRenaming (Map.add a2 a2' renamings) (Set.add a2' active_assumptions) p2)
            else  (a2, alphaRenaming renamings (Set.add a2 active_assumptions) p2)
        Cut (ar p1, (a2', f2, p2'))
    | PBC   ((a, f), p) ->
        let (a', p') =
            if Set.contains a active_assumptions then
                let a' = newName active_assumptions a
                (a', alphaRenaming (Map.add a a' renamings) (Set.add a' active_assumptions) p)
            else (a, alphaRenaming renamings (Set.add a active_assumptions) p)
        PBC  ((a', f), p')
    | ExiE  (a2, p1, (v2, p2)) ->
        let (a2', p2') =
            if Set.contains a2 active_assumptions then
                let a2' = newName active_assumptions a2
                (a2', alphaRenaming (Map.add a2 a2' renamings) (Set.add a2' active_assumptions) p2)
            else  (a2, alphaRenaming renamings (Set.add a2 active_assumptions) p2)
        ExiE (a2', ar p1, (v2, p2'))
    | ConE1 p -> ConE1 (ar p)
    | ConE2 p -> ConE2 (ar p)
    | ConI  (p1, p2) -> ConI  (ar p1, ar p2)
    | DisI1 (p, f) -> DisI1 (ar p, f)
    | DisI2 (f, p) -> DisI2 (f, ar p)
    | ImpE  (p1, p2) -> ImpE  (ar p1, ar p2)
    | NegE  (p1, p2) -> NegE  (ar p1, ar p2)
    | BotE  (p, f) -> BotE  (ar p, f)
    | TopI -> TopI
    | ExiI  (f, p, t, v) -> ExiI  (f, ar p, t, v)
    | AllE  (p, t) -> AllE  (ar p, t)
    | AllI  ((v1,p),v2) -> AllI ((v1,ar p),v2)
    | EqI   t -> EqI t
    | EqE   ((f, v), p1, p2) -> EqE   ((f, v), ar p1, ar p2)
    
let rec replaceAssumption assump_name replacement_proof proof : Proof = //active_assumptions dangerous_assumptions
    let ra = replaceAssumption assump_name replacement_proof
    match proof with
    | Assumption an -> if an = assump_name then replacement_proof else proof
    | ConE1 p -> ConE1 (ra p)
    | ConE2 p ->  ConE2 (ra p)
    | ConI  (p1, p2) -> ConI  (ra p1, ra p2) 
    | DisE  (dis_p, (a1, p1), (a2, p2)) ->
        // let p1' = if Set.contains a1 dangerous_assumptions then ra (replaceAssumption active_assumptions dangerous_assumptions a1 (Assumption "new_name") p1) else ra p1
        // let p2' = if a2 = assump_name then p2 else ra p2
        let p1' = if a1 = assump_name then p1 else ra p1
        let p2' = if a2 = assump_name then p2 else ra p2
        DisE  (ra dis_p, (a1, p1'), (a2, p2'))
    | DisI1 (p1, f2) -> DisI1 (ra p1, f2)
    | DisI2 (f1, p2) -> DisI2 (f1, ra p2) 
    | ImpE  (p1, p2) -> ImpE  (ra p1, ra p2) 
    | ImpI  ((lhs_a, lhs_f), p) ->
        let p' = if lhs_a = assump_name then p else ra p
        ImpI  ((lhs_a, lhs_f), p')
    | NegE  (p, neg_p) -> NegE  (ra p, ra neg_p)
    | NegI  ((a, f), p) ->
        let p' = if a = assump_name then p else ra p
        NegI  ((a, f), p')
    | BotE  (bot_p, f) -> BotE  (ra bot_p, f)
    | Cut (p1, (a, f, p2)) ->
        let p2' = if a = assump_name then p2 else ra p2
        Cut (p1, (a, f, p2'))
    // Classic Propositional Rules
    | PBC   ((a_name, f), p) -> 
        let p' = if a_name = assump_name then p else ra p
        PBC   ((a_name, f), p')
    // Intuitionistic First-Order Rules
    | ExiE  (a_name, p1, (v_name, p2)) -> 
        let p2' = if a_name = assump_name then p2 else ra p2
        ExiE  (a_name, ra p1, (v_name, p2'))
    | ExiI  (f, p, t, v_name) -> ExiI  (f, ra p, t, v_name)
    | AllE  (p, t) -> AllE  (ra p, t)
    | AllI  ((v_name1, p), v_name2) -> AllI  ((v_name1, ra p), v_name2)
    | TopI
    | EqI _ -> proof
    | EqE   ((f, v_name), p1, p2) -> EqE   ((f, v_name), ra p1, ra p2)

let normalizeProof ((pred_fun_arities, antecedents, succedent, proof) : ProofSchema) : ProofSchema =
    let alpha_renamed_proof = alphaRenaming (Map.empty) (Map.toList antecedents |> List.map fst |> Set.ofList) proof
    let rec normalizeProofHelper proof =
        let np = normalizeProofHelper
        match proof with
        | Assumption an -> proof
        | ConE1 p ->
            match np p with
            | ConI (p', _) -> p'
            | p' -> ConE1 p'
        | ConE2 p ->
            match np p with
            | ConI (_, p') -> p'
            | p' -> ConE2 p'
        | ConI  (p1, p2) -> ConI (np p1, np p2)
            // match (np p1, np p2) with
            // | (ConE1 (p_and1) , ConE2 (p_and2)) when p_and1 = p_and2 -> p_and1 // Corresponds to opposite direction of expansion rule p. 8, will this ever be hit?
            // | (p1', p2') -> ConI (p1', p2')
        
        | DisE  (dis_p, (a1, p1), (a2, p2)) ->
            match np dis_p with
            | DisI1 (dis1_p, _) -> replaceAssumption a1 dis1_p p1 |> np
            | DisI2 (_, dis2_p) -> replaceAssumption a2 dis2_p p2 |> np
            | dis_p' -> DisE (dis_p', (a1, np p1), (a2, np p2))
        
        | DisI1 (p1, f2) -> DisI1 (np p1, f2)
        | DisI2 (f1, p2) -> DisI2 (f1, np p2) 
        
        
        | ImpE  (p1, p2) ->
            match (np p1, np p2) with
            | (ImpI ((lhs_a, lhs_f), rhs_p), p2') -> np (replaceAssumption lhs_a p2' rhs_p)
            | (p1', p2') -> ImpE (p1', p2')

        | ImpI  ((a_name, lhs_f), p) -> ImpI  ((a_name, lhs_f), np p)
        | NegE  (p, neg_p) -> 
            let p' = np p
            match np neg_p with
            | NegI ((a_name, f), p2) -> replaceAssumption a_name p' p2 |> np
            | neg_p' -> NegE  (p', neg_p')
        | NegI  ((a_name, f), p) -> NegI  ((a_name, f), np p)
        | BotE  (bot_p, f) when f = Bot -> np bot_p
        | BotE  (bot_p, f) -> BotE  (np bot_p, f)
        | Cut (p1, (a_name, f, p2)) -> Cut (np p1, (a_name, f, np p2))
        // Classic Propositional Rules
        | PBC   ((a_name, f), p) -> 
            match np p with
            | NegE (p1, p1_neg) when p1_neg = Assumption a_name && (not (usingAssumption a_name p1)) -> np p1
            | p' -> PBC   ((a_name, f), p') 
            // PBC   ((a_name, f), np p)
        // Intuitionistic First-Order Rules
        | ExiE  (a_name, p1, (v_name, p2)) -> ExiE  (a_name, np p1, (v_name, np p2))
        | ExiI  (f, p, t, v_name) -> ExiI  (f, np p, t, v_name)
        | AllE  (p, t) -> AllE  (np p, t)
        | AllI  ((v_name1, p), v_name2) -> AllI  ((v_name1, np p), v_name2)
        | TopI
        | EqI _ -> proof
        | EqE   ((f, v_name), p1, p2) -> EqE   ((f, v_name), np p1, np p2)
    
    (pred_fun_arities, antecedents, succedent, normalizeProofHelper alpha_renamed_proof)
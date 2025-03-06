module ProofNormalization

open ProofSyntax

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

let rec replaceAssumption assump_name replacement_proof proof : Proof =
    let ra = replaceAssumption assump_name replacement_proof
    match proof with
    | Assumption an -> if an = assump_name then replacement_proof else proof
    | ConE1 p -> ConE1 (ra p)
    | ConE2 p ->  ConE2 (ra p)
    | ConI  (p1, p2) -> ConI  (ra p1, ra p2) 
    | DisE  (dis_p, (a1, p1), (a2, p2)) ->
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

let rec normalizeProof proof =
    let np = normalizeProof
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
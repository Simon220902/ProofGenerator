module ProofGenerator

open ProofSyntax

(*
- Start looking at proof search (propositional fragment for now)
  - extract(elim) / construct(intro) choices at every step
    - breadth-first search or iterative deepening
  - also PBC at any/some places
  - may reduce search space at cost of not always finding shortest proof
    - eg always use and-intro and implies-intro whenever possible
  - may (or may not) want to find multiple/all proofs of same sequent,
    e.g. "A ∧ A |- A" can be shown in two ways.
    - corresponds to finding all (normal-form) lambda-terms of a given type.
  - probably fastest path to "solve LiCS proof-search exercises"
*)

(*
  | Top | Bot
  | Neg of Formula
  | Con of Formula * Formula
  | Dis of Formula * Formula
  | Imp of Formula * Formula
  | Pred of PredName * (Term list)
  | All of VarName * Formula
  | Exi of VarName * Formula
  | Eq  of Term * Term  
*)

type Antecedent = Formula * Proof

let findCon pred antecedents =
    List.filter (fun antecedent -> 
        match antecedent with
        | Con (pred', _), proof when pred = pred' -> true 
        | Con (_, pred'), proof when pred = pred' -> true
        | _ -> None
    ) antecedents

let rec findDisAntecedent antecedents =
    List.filter (fun f -> match f with | Dis _ -> true | _ -> false) antecedents

let rec dfs depth antecedents goal : Proof option =
    if depth = 0 then None
    match goal with
    | Con (f1, f2) ->
        let proof_f1_opt = dfs (depth-1) antecedents f1
        let proof_f2_opt = dfs (depth-1) antecedents f2
        Option.map2 ConI proof_f1_opt proof_f2_opt
    | Pred (pn, _) -> // No terms since we are in the propositional fragment
        



    // | Neg f ->
    //     let proof_f_opt = dfs (depth-1) (f::antecedents) Bot
    //     Option.map NegI proof_f_opt
    // | Dis (f1, f2) ->
    //     // DisI1, DisI2, DisE, BotE and PBC, 5 outgoing edges.
    //     let try_DisI1 =
    //         dfs (depth-1) antecedents f1
    //         |> Option.map (fun proof_f1 -> DisI1 (proof_f1, f2))
    //     if Option.isSome try_DisI1 then Option.get try_Dis1

    //     let try_DisI2 =
    //         dfs (depth-1) antecedents f2
    //         |> Option.map (fun proof_f2 -> DisI2 (f1, proof_f2))
    //     if Option.isSome try_DisI1 then Option.get try_Dis1

    //     let try_DisE =
    //         dfs (depth-1) antecedents f2
    //         |> Option.map (fun proof_f2 -> DisE (LEM f1, ("DisE1_Assump", proof_f2), ("DisE2_Assump", )))
    //         // let dis_antecedents = findDisAntecedent antecedents
    //         // List.map (fun antecedent -> 
    //         //     dfs (depth-1) antecedents f2
    //         //     |> Option.map (fun proof_f2 -> DisE (f1, proof_f2))) dis_antecedents
    //     if Option.isSome try_DisI1 then Option.get try_Dis1

let iterativeDeepening max_depth antecedents succedent =
    let rec helper cur_depth =
        match dfs cur_depth antecedents succedent with
        | Some proof -> proof
        | None -> helper (cur_depth + 1)
    helper 1


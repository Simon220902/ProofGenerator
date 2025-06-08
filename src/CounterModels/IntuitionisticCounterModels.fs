module IntuitionisticCounterModels

open ProofSyntax
//open System.Collections.Generic.

type World = Set<PredName>

type WorldID = int
type Transition = Set<PredName> * WorldID
type KripkeModel = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>
// type KripkeModel' = Set<WorldID> * Map<WorldID, Set<WorldId> * Map<WorldID, Set<PredName>>
// let isProperKripkeModel (km : KripkeModel') : bool =
//   let isReflexive ((worlds, transition_map, valuation_map) : KripkeModel') : bool =
//     Set.fold (fun b w ->
//       match Map.tryFind w with
//       | Some w' when w' = w -> b
//       | _ -> false
//     ) true worlds
//   let isTransitive ((worlds, transition_map, valuation_map) : KripkeModel') : bool =
//     let rec getTransitiveClosure (w : WorldID) : Set<WorldID> =
//       match Map.tryFind w transition_map with
//       | Some ws' -> Set.union ws' (Set.unionMany (Set.map getTransitiveClosure ws))
//       | None -> Set.empty
//     Set.fold (fun b w ->
//       let ws' = 
//         match Map.tryFind w transition_map with
//         | Some ws' -> ws'
//         | None -> Set.empty
//       let ws'' = getTransitiveClosure w
//       b && (ws' = ws'')
//     ) true worlds

//   let isMonotone ((worlds, transition_map, valuation_map) : KripkeModel') : bool =
//     let rec isMontoneWorld prev_atoms w : bool =
//       match Map.tryFind w valuation_map with
//       | Some atoms ->
//         if Set.isSubset prev_atoms atoms then
//           match Map.tryFind w transition_map with
//           | Some ws' ->
//             Set.fold (fun b w' ->
//               b && (isMontoneWorld atoms w')
//             ) true ws'
//           | None -> true
//         else false
//       | None -> failwithf "World %i was not in valuation map for %A" w (worlds, transition_map, valuation_map)
//     Set.fold (fun b w' ->
//       b && (isMontoneWorld Set.empty w')
//     ) true worlds
//   (isReflexive km) && (isTransitive km) && (isMonotone km)

// let trial_kripke_model : KripkeModel' = ((0, Set.empty), Map.ofList [(0, Set.ofList [(Set.singleton "A", 1);(Set.singleton "B", 2)])])

// We don't think this works properly quite yet!
let ppKripkeModel ((w0, p0), transitions) =
  let rec helper (pi, wi) =
    let next_worlds =
      match Map.tryFind wi transitions with
      | Some next_worlds -> next_worlds
      | None -> Set.empty
    sprintf "{%s}(%s)" (String.concat "," pi) (String.concat "," (Set.map helper next_worlds))
  helper (p0, w0)

type CRIP =
  | Axiom of World
  | R1 of CRIP
  | R2 of CRIP
  | R3 of CRIP
  | R4 of CRIP
  | R5 of CRIP
  | R6 of CRIP
  | R7 of CRIP
  | R8 of CRIP
  | R9 of CRIP
  | R10 of CRIP
  | R11 of (CRIP list) * (CRIP list) * World
  | R11' of CRIP

type CRIPSequent = (Formula list) * (Formula list)

type IterativeDeepeningOption<'a> = Something of 'a | MaybeSomething | Nothing

// type CripOption = SomeCounter of CRIP | NoneCounter | ImpossibleCounter
type CripOption = SomeCounter of CRIP | NoneCounter | ImpossibleCounter

let toCripOption crip_opt =
  match crip_opt with
  | Some c -> SomeCounter c
  | None -> NoneCounter

let fromCripOption crip_opt =
  match crip_opt with
  | SomeCounter c -> Some c
  | _ -> None
let isDisjoint gamma delta = (Set.intersect (Set.ofList gamma) (Set.ofList delta)) = Set.empty

let isAtom (f : Formula) : bool =
  match f with
  // | Top | Bot | Pred _ -> true
  | Bot | Pred _ -> true
  | _ -> false

let isAtomicImplication (f : Formula) : bool =
  match f with
  | Imp (A, B) when isAtom A -> true
  | _ -> false

let isNestedImplication (f : Formula) : bool =
  match f with
  | Imp (Imp (C, D), B) -> true
  | _ -> false

let rec boolAndFoldCutOff (func : bool -> 'A -> bool) (acc : bool) (lst : List<'A>)  =
  match lst with
  | elm::rst -> 
    if func acc elm then boolAndFoldCutOff func acc rst
    else false
  | [] -> acc
let applyAxiom ((gamma, delta) : CRIPSequent) : (Formula list) option =
  let delta_only_atoms = boolAndFoldCutOff (fun b f -> b && (isAtom f)) true delta
  if delta_only_atoms then 
    let gamma' = List.filter (fun f -> not (isAtomicImplication f)) gamma
    let gamma_no_bot () = boolAndFoldCutOff (fun b f -> match f with Bot -> false | _ -> b) true gamma'
    let gamma'_only_atoms () = List.fold (fun b f -> b && (isAtom f)) true gamma'
    let gamma'_delta_disjoint () = isDisjoint delta gamma'
    let ps () = List.filter (fun f -> isAtomicImplication f) gamma |> List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f))
    let gamma'_no_p () = isDisjoint gamma' (ps ())
    if   not (gamma_no_bot ())          then None
    elif not (gamma'_only_atoms ())     then None
    elif not (gamma'_delta_disjoint ()) then None
    elif not (gamma'_no_p ())           then None
    else Some gamma'
  else None

let tryRule1 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Con (A, B) -> Some ((A::B::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule2 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Con (A, B) -> Some (gamma,  (A::(List.removeAt i delta)))
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

let tryRule3 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Con (A, B) -> Some (gamma,  (B::(List.removeAt i delta)))
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

let tryRule4 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Dis (A, B) -> Some ((A::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule5 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Dis (A, B) -> Some ((B::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule6 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Dis (A, B) -> Some (gamma, (A::B::(List.removeAt i delta)))
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

let tryRule7 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  let (atoms, atomic_implications, gamma') =
    List.fold (fun (a, a_imp, g') A ->
      if isAtom A then (A::a, a_imp, g')
      elif isAtomicImplication A then (a, A::a_imp, g')
      else (a, a_imp, A::g')
    ) ([], [], []) gamma

  List.fold (fun res_opt p  ->
    if Option.isNone res_opt then
      List.fold (fun res_opt' (i, f) ->
        let (p_i, b_i) = match f with Imp (p_i, b_i) -> (p_i, b_i) | _ -> failwithf "Expected %s to be implication" (ppFormula f)
        if Option.isNone res_opt' && p = p_i then
          Some (b_i::(atoms@(List.removeAt i atomic_implications)@gamma'), delta)
        else res_opt'
      ) res_opt (List.indexed atomic_implications)
    else res_opt
  ) None atoms

let tryRule8 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp (Dis (C, D), B) -> Some (((Imp (C, B))::(Imp (D, B))::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule9 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp (Con (C, D), B) -> Some ((Imp(C, Imp(D, B))::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule10 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Imp(Imp(C, D), B) -> Some ((B::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule11' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  // List.fold (fun res_opt (i, f) ->
  //   if Option.isNone res_opt then
  //     match f with
  //     | Imp(A,B) -> Some ((A::gamma), B :: List.removeAt i delta)
  //     | _ -> None
  //   else res_opt
  // ) None (List.indexed delta)
  // Maybe our implementation is actually justified???
  match delta with // This is actually what rule (11') says (and it seems to work?)
  | [Imp(A,B)] -> Some ((A::gamma), [B])
  | _ -> None

///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////
let rec disprove_deepening_step depth ((gamma, delta) : CRIPSequent) : CripOption =
  let dp_step_min1 =
    // printfn "INTERNAL RECURSIVE CALL"
    disprove_deepening_step (depth - 1)
  
  let tryAxiom ((gamma, delta) : CRIPSequent) : CRIP option =
    applyAxiom (gamma, delta)
    |> 
    Option.map (fun gamma' -> 
      gamma'
      |> List.filter (fun f -> match f with Pred _ -> true | _ -> false)
      |> List.map (fun f -> match f with Pred (pn,_) -> pn | _ -> failwithf "All none predicate formula should be filted out before this.")
      |> Set.ofList
      |> Axiom
    )

  let tryElseNext (try_rule : CRIPSequent -> CripOption) (crip_opt: CripOption) =
    match crip_opt with
    | NoneCounter -> try_rule (gamma, delta)
    | _ -> crip_opt

  let applyTryRuleCutoff (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    let fits = try_rule (gamma, delta)
    match fits with
    | Some crip_seq ->
      match dp_step_min1 crip_seq with
      | SomeCounter counter -> SomeCounter (rule counter)
      | ImpossibleCounter -> ImpossibleCounter
      | NoneCounter -> NoneCounter
    | None -> NoneCounter

  let applyTryRule (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    match try_rule (gamma, delta) with
    | Some crip_seq ->
      match dp_step_min1 crip_seq with
      | SomeCounter counter -> SomeCounter (rule counter)
      | ImpossibleCounter -> NoneCounter
      | NoneCounter -> NoneCounter
    | None -> NoneCounter
   

  let applyTryRuleAllCombi (rule: CRIP -> CRIP) try_rule ((gamma, delta) : CRIPSequent) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | SomeCounter counter -> SomeCounter counter
        | _ -> dp_step_min1 (delta, gamma)
      ) NoneCounter
    |> function | SomeCounter counter -> SomeCounter (rule counter) | _ -> NoneCounter

  let tryRule11 (gamma, delta) =
    let delta_implications_LHS_RHS, delta =
      List.fold (fun (di, d) f ->
        match f with
        | Imp (A, B) -> ((A, B)::di, d)
        | _ -> (di, f::d)
      ) ([],[]) delta
    let gamma' = gamma
    let gamma_nested_implications, gamma =
      List.fold (fun (ni, g) (i, f) ->
        match f with
        | Imp (Imp (C, D), B) -> ((i, (C, D, B))::ni, g)
        | _ -> (ni, f::g)
      ) ([], []) (List.indexed gamma')
    // Every formula in Gamma is either atomic or an atomic implication and
    let gamma_either_atomic_implication_or_atom () = boolAndFoldCutOff (fun b f -> b && ((isAtom f) || (isAtomicImplication f))) true gamma
    let gamma_atomic_implications = List.filter (fun f -> isAtomicImplication f) gamma
    let gamma_atoms = List.filter (fun f -> isAtom f) gamma
    let ps_of_atomic_implication = List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f)) gamma_atomic_implications
    // none of the antecedents of the atomic implications are equal to any of the atomic formulae
    let gamma_contains_no_atom_of_atomic_implication () = isDisjoint gamma_atoms ps_of_atomic_implication
    let gamma_contains_no_bot () = boolAndFoldCutOff (fun acc f -> match f with Bot -> acc && false | _ -> acc ) true gamma_atoms
    // Delta contains only atomic formula
    let all_delta_atomic () = boolAndFoldCutOff (fun b f -> b && (isAtom f)) true delta

    // Gamma and Delta are disjoint
    let isDeltaGammaDisjoint () = isDisjoint gamma delta

    // OWN HEURISTIC: Gamma must not contain Bot
    if (gamma_either_atomic_implication_or_atom ()) && (gamma_contains_no_atom_of_atomic_implication ()) && (all_delta_atomic ()) && (isDeltaGammaDisjoint ()) && (gamma_contains_no_bot ()) then //&& ((delta_implications_LHS_RHS.Length+gamma_nested_implications.Length) > 0) then // && gamma_contains_no_bot then
      let cdb_imp_proofs_opt =
        List.fold (fun res_opt_list (i, (Ci, Di, Bi)) ->
          match res_opt_list with
          | Something p_lst ->
            let gammai = List.removeAt i gamma' 
            dp_step_min1 ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
            |> function
              | SomeCounter counter -> Something (counter::p_lst)
              | NoneCounter -> MaybeSomething
              | ImpossibleCounter -> Nothing
          | nothing -> nothing
        ) (Something []) gamma_nested_implications
      match cdb_imp_proofs_opt with
      | Something cdb_imp_proofs ->
        let ef_imp_proofs_opt =
          List.fold (fun res_opt_list (E, F) ->
            match res_opt_list with
            | Something p_lst ->
              dp_step_min1 (E::gamma', [F])
              |> function
                | SomeCounter counter -> Something (counter::p_lst)
                | NoneCounter -> MaybeSomething
                | ImpossibleCounter -> Nothing
            | nothing -> nothing
          ) (Something []) delta_implications_LHS_RHS
        match ef_imp_proofs_opt with
        | Something ef_imp_proofs ->
          let w =
            gamma_atoms
            |> List.map (fun f -> match f with Pred (pn,_) -> Some pn | _ -> None)
            |> List.filter Option.isSome
            |> List.map Option.get
            |> Set.ofList
          SomeCounter (R11 (cdb_imp_proofs, ef_imp_proofs, w))
        | Nothing -> ImpossibleCounter
        | MaybeSomething -> NoneCounter
      | Nothing -> ImpossibleCounter
      | MaybeSomething -> NoneCounter
    else ImpossibleCounter
  if depth <= 0 then NoneCounter
  else
    tryAxiom (gamma, delta) |> toCripOption
    |> tryElseNext  (applyTryRuleCutoff   R1   tryRule1)
    |> tryElseNext  (applyTryRule         R2   tryRule2)
    |> tryElseNext  (applyTryRuleCutoff   R3   tryRule3)
    |> tryElseNext  (applyTryRule         R4   tryRule4) 
    |> tryElseNext  (applyTryRuleCutoff   R5   tryRule5)
    |> tryElseNext  (applyTryRuleCutoff   R6   tryRule6)
    |> tryElseNext  (applyTryRuleCutoff   R7   tryRule7)
    |> tryElseNext  (applyTryRuleCutoff   R9   tryRule9)
    |> tryElseNext  (applyTryRuleCutoff   R8   tryRule8)
    // |> tryElseNext  (applyTryRule         R11' tryRule11') // This can be CUT OFF?? (wrt CRIP prolog)
    |> tryElseNext  (applyTryRuleCutoff         R11' tryRule11') // This can be CUT OFF?? (wrt CRIP prolog)
    |> tryElseNext  (applyTryRuleAllCombi R10  tryRule10)
    // |> tryElseNext  (fun arg -> tryRule11 arg) 
    |> function
      | NoneCounter -> 
        match tryRule11 (gamma, delta) with
        | ImpossibleCounter
        | NoneCounter -> NoneCounter
        | counter -> counter
      | crip_opt -> crip_opt

let disprove_iterative_deepening max_depth start_depth ((gamma, delta) : CRIPSequent) : CRIP option =
  let rec helper cur_depth =
    match disprove_deepening_step cur_depth (gamma, delta) with
    | NoneCounter ->
      if cur_depth >= max_depth then None
      else
        helper (cur_depth + 1)
    | ImpossibleCounter -> None
    | SomeCounter cm -> Some cm
  helper start_depth
///////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////////


let rec disprove ((gamma, delta) : CRIPSequent) : CRIP option =
  let tryAxiom ((gamma, delta) : CRIPSequent) : CRIP option =
    applyAxiom (gamma, delta)
    |> 
    Option.map (fun gamma' -> 
      gamma'
      |> List.filter (fun f -> match f with Pred _ -> true | _ -> false)
      |> List.map (fun f -> match f with Pred (pn,_) -> pn | _ -> failwithf "All none predicate formula should be filted out before this.")
      |> Set.ofList
      |> Axiom
    )

  let tryElseNext (try_rule : CRIPSequent -> CripOption) (crip_opt: CripOption) =
    match crip_opt with
    | NoneCounter -> try_rule (gamma, delta)
    | _ -> crip_opt

  let applyTryRuleCutoff (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    let fits = try_rule (gamma, delta)
    match fits with
    | Some _ ->
      match fits |> Option.map disprove|> Option.flatten|> Option.map rule with
      | Some crip -> SomeCounter crip
      | None -> ImpossibleCounter
    | None -> NoneCounter

  let applyTryRule (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    try_rule (gamma, delta)
    |> Option.map disprove
    |> Option.flatten
    |> Option.map rule
    |> toCripOption

  let applyTryRuleAllCombi (rule: CRIP -> CRIP) try_rule ((gamma, delta) : CRIPSequent) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | Some _ -> result
        | None -> disprove (delta, gamma)
      ) None
    |> Option.map rule
    |> toCripOption

  let tryRule11 (gamma, delta) =
    let delta_implications_LHS_RHS, delta =
      List.fold (fun (di, d) f ->
        match f with
        | Imp (A, B) -> ((A, B)::di, d)
        | _ -> (di, f::d)
      ) ([],[]) delta
    let gamma' = gamma
    let gamma_nested_implications, gamma =
      List.fold (fun (ni, g) (i, f) ->
        match f with
        | Imp (Imp (C, D), B) -> ((i, (C, D, B))::ni, g)
        | _ -> (ni, f::g)
      ) ([], []) (List.indexed gamma')
    // Every formula in Gamma is either atomic or an atomic implication and
    let gamma_either_atomic_implication_or_atom () = boolAndFoldCutOff (fun b f -> b && ((isAtom f) || (isAtomicImplication f))) true gamma
    let gamma_atomic_implications = List.filter (fun f -> isAtomicImplication f) gamma
    let gamma_atoms = List.filter (fun f -> isAtom f) gamma
    let ps_of_atomic_implication = List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f)) gamma_atomic_implications
    // none of the antecedents of the atomic implications are equal to any of the atomic formulae
    let gamma_contains_no_atom_of_atomic_implication () = isDisjoint gamma_atoms ps_of_atomic_implication
    let gamma_contains_no_bot () = boolAndFoldCutOff (fun acc f -> match f with Bot -> acc && false | _ -> acc ) true gamma_atoms
    // Delta contains only atomic formula
    let all_delta_atomic () = boolAndFoldCutOff (fun b f -> b && (isAtom f)) true delta

    // Gamma and Delta are disjoint
    let isDeltaGammaDisjoint () = isDisjoint gamma delta

    // OWN HEURISTIC: Gamma must not contain Bot
    if (gamma_either_atomic_implication_or_atom ()) && (gamma_contains_no_atom_of_atomic_implication ()) && (all_delta_atomic ()) && (isDeltaGammaDisjoint ()) && (gamma_contains_no_bot ()) then //&& ((delta_implications_LHS_RHS.Length+gamma_nested_implications.Length) > 0) then // && gamma_contains_no_bot then
      let cdb_imp_proofs_opt =
        List.fold (fun res_opt_list (i, (Ci, Di, Bi)) ->
          match res_opt_list with
          | Some p_lst ->
            let gammai = List.removeAt i gamma' 
            disprove ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
            |> Option.map (fun p -> p::p_lst) 
          | None -> None
        ) (Some []) gamma_nested_implications
      match cdb_imp_proofs_opt with
      | Some cdb_imp_proofs ->
        let ef_imp_proofs_opt =
          List.fold (fun res_opt_list (E, F) ->
            match res_opt_list with
            | Some p_lst ->
              disprove (E::gamma', [F])
              |> Option.map (fun p -> p::p_lst) 
            | None -> None
          ) (Some []) delta_implications_LHS_RHS
        match ef_imp_proofs_opt with
        | Some ef_imp_proofs ->
          let w =
            gamma_atoms
            |> List.map (fun f -> match f with Pred (pn,_) -> Some pn | _ -> None)
            |> List.filter Option.isSome
            |> List.map Option.get
            |> Set.ofList
          Some (R11 (cdb_imp_proofs, ef_imp_proofs, w))
        | None -> None
      | None -> None
    else None

  tryAxiom (gamma, delta) |> toCripOption
  |> tryElseNext  (applyTryRuleCutoff   R1   tryRule1)
  |> tryElseNext  (applyTryRule         R2   tryRule2)
  |> tryElseNext  (applyTryRuleCutoff   R3   tryRule3)
  |> tryElseNext  (applyTryRule         R4   tryRule4) 
  |> tryElseNext  (applyTryRuleCutoff   R5   tryRule5)
  |> tryElseNext  (applyTryRuleCutoff   R6   tryRule6)
  |> tryElseNext  (applyTryRuleCutoff   R7   tryRule7)
  |> tryElseNext  (applyTryRuleCutoff   R9   tryRule9)
  |> tryElseNext  (applyTryRuleCutoff   R8   tryRule8)
  // |> tryElseNext  (applyTryRule         R11' tryRule11') // This can be CUT OFF?? (wrt CRIP prolog)
  |> tryElseNext  (applyTryRuleCutoff         R11' tryRule11') // This can be CUT OFF?? (wrt CRIP prolog)
  |> tryElseNext  (applyTryRuleAllCombi R10  tryRule10)
  |> tryElseNext  (fun arg -> tryRule11 arg |> toCripOption) 
  |> fromCripOption


type WorldTree = B of Set<PredName> * Set<WorldTree>

let rec ppWorldTree (B (atoms, wts)) =
  sprintf "(%s){%s}" (String.concat ", " atoms) (String.concat ", " (Set.map ppWorldTree wts))

let makeCounterModel (disproof : CRIP) : KripkeModel * int =
  let mutable world_counter = 0
  let newWorldNum () =
    world_counter <- world_counter + 1
    world_counter - 1
  
  let rec makeCounterModelHelper' cur_world atoms relations disproof : KripkeModel =
    match disproof with
    | Axiom w -> ((cur_world, Set.union w atoms), relations)
    | R1 p | R2 p | R3 p | R4 p | R5 p | R6 p | R7 p | R8 p | R9 p | R10 p | R11' p -> makeCounterModelHelper' cur_world atoms relations p
    | R11 (pKs, pK's, w) -> // (CRIP list) * (CRIP list) * World
      let atoms' = Set.union w atoms
      let relations' =
        List.fold (fun relations p ->
          let wp = newWorldNum ()
          let ((_, w_atoms), relations') = makeCounterModelHelper' wp atoms' relations p
          let transitions =
            match Map.tryFind cur_world relations' with
            | Some trans -> trans
            | None -> Set.empty
          Map.add cur_world (Set.add (w_atoms-atoms', wp) transitions) relations'
        ) relations (pKs@pK's)
      ((cur_world, atoms'), relations')
  let w0 = newWorldNum ()
  (makeCounterModelHelper' w0 Set.empty Map.empty disproof, world_counter)


let rec removeUnnecessaryIntermediateWorlds (B (atoms, wts)) =
  // (){(){wts}} => (){wts}
  if atoms = Set.empty && Set.count wts = 1 then
    match Set.minElement wts with
    | B (atoms', wts') when atoms' = Set.empty -> B (atoms', Set.map removeUnnecessaryIntermediateWorlds wts')
    | _ -> B (atoms, Set.map removeUnnecessaryIntermediateWorlds wts)
  else B (atoms, Set.map removeUnnecessaryIntermediateWorlds wts)


let makeCounterModelWorldTree (disproof : CRIP) : WorldTree =
  let rec makeCounterModelWorldTreeHelper prev_atoms (disproof : CRIP) : WorldTree =
    match disproof with
    | Axiom atoms -> B (atoms - prev_atoms, Set.empty)
    | R1 dp | R2 dp | R3 dp | R4 dp | R5 dp | R6 dp | R7 dp | R8 dp | R9 dp | R10 dp | R11' dp -> makeCounterModelWorldTreeHelper prev_atoms dp
    | R11 (pKs, pK's, atoms) ->
      let new_atoms = atoms - prev_atoms
      B (new_atoms, List.map (makeCounterModelWorldTreeHelper (Set.union new_atoms prev_atoms)) (pKs@pK's) |> Set.ofList)
  makeCounterModelWorldTreeHelper Set.empty disproof //|> removeUnnecessaryIntermediateWorlds // It doesn't actually make a difference for size=5 with preds=3?

// let makeKripkeModel (disproof : CRIP) : WorldID * KripkeModel' =
//   // type KripkeModel' = Set<WorldID> * Map<WorldID, Set<WorldId> * Map<WorldID, Set<PredName>>
//   let mutable id = 0
//   let getNewWorldId () = 
//     let id' = id
//     id <- id + 1
//     id'

//   let rec helper disproof (worlds, move, valuation_map) : WorldID * KripkeModel' =
//     match disproof with
//     | R1 d | R2 d | R3 d | R4 d | R5 d
//     | R6 d | R7 d | R8 d | R9 d | R10 d | R11' d -> helper d (worlds, move, valuation_map)
//     | Axiom atoms ->
//       let newWorld = getNewWorldId ()
//       (newWorld, (Set.add newWorld worlds, Map.add newWorld (Set.singleton newWorld) move, Map.add newWorld atoms move))
//     | R11 (dps', dps'', atoms) ->
//       let newWorld = getNewWorldId ()
//       let 
//       (newWorld, (Set.add newWorld worlds, Map.add newWorld (Set.singleton newWorld) move, Map.add newWorld atoms move))
//   let transitive



let rec checkFormulaInModel (((cur_world, atoms), relations) : KripkeModel)  (f : Formula) : bool =
  let cf = checkFormulaInModel ((cur_world, atoms), relations)
  match f with
  | Top -> true
  | Bot -> false
  | Pred (pn, _) -> Set.contains pn atoms
  | Con (f1, f2) -> (cf f1) && (cf f2)
  | Dis (f1, f2) -> (cf f1) || (cf f2)
  | Imp (f1, f2) ->
    ((not (cf f1)) || (cf f2))
    &&
    ( // For all > part
      match Map.tryFind cur_world relations with
      | Some trans ->
        Set.fold (fun b (new_atoms, next_world) ->
          b && (checkFormulaInModel ((next_world, Set.union atoms new_atoms), relations) f)
        ) true trans
      | None -> true
    )
  | Neg f' ->
    (not (cf f'))
    &&
    ( // For all > part
      match Map.tryFind cur_world relations with
      | Some trans ->
        Set.fold (fun b (new_atoms, next_world) ->
          b && (checkFormulaInModel ((next_world, Set.union atoms new_atoms), relations) f)
        ) true trans
      | None -> true
    )
  | All _ | Exi _ | Eq  _ -> failwith "Can't check first-order formulas!"

let rec checkFormulaInWorldTree  (B (atoms, subtrees) : WorldTree) (f : Formula) : bool = //(((cur_world, atoms), relations) : KripkeModel')  (f : Formula) : bool =
  let cf = checkFormulaInWorldTree (B (atoms, subtrees))
  match f with
  | Top -> true
  | Bot -> false
  | Pred (pn, _) -> Set.contains pn atoms
  | Con (f1, f2) -> (cf f1) && (cf f2)
  | Dis (f1, f2) -> (cf f1) || (cf f2)
  | Imp (f1, f2) ->
    ((not (cf f1)) || (cf f2))
    &&
    (Set.fold (fun b subtree -> b && checkFormulaInWorldTree subtree f) true subtrees)
  | Neg f' ->
    (not (cf f'))
    &&
    (Set.fold (fun b subtree -> b && checkFormulaInWorldTree subtree f) true subtrees)
  | All _ | Exi _ | Eq  _ -> failwith "Can't check first-order formulas!"

let translateWorldTreeToCounterModel world_tree : int * KripkeModel =
  let mutable world_counter = 0
  let newWorldNum () =
    world_counter <- world_counter + 1
    world_counter - 1
  let root_wid = newWorldNum()
  let intial_preds, children = 
    match world_tree with
    | B (preds, world_tree_set) -> preds, world_tree_set
  let intial_world = (root_wid, intial_preds)
  let rec helper (from_id : int) (transition_map: Map<WorldID, Set<Transition>>) (world_tree_set : Set<WorldTree>) =
    Set.fold (fun transition_map' world_tree ->
      match world_tree with
      | B (preds, world_tree_set) ->
        let new_wid = newWorldNum ()
        let transition_map' =
          match Map.tryFind from_id transition_map' with
          | Some transitions ->
            Map.add from_id (Set.add (preds, new_wid) transitions) transition_map'
          | None ->
            Map.add from_id (Set.singleton (preds, new_wid)) transition_map'
        helper new_wid transition_map' world_tree_set) transition_map world_tree_set
  
  (world_counter, (intial_world, helper root_wid Map.empty children))

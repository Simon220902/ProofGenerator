module IntuitionisticCounterModels

open ProofSyntax

type World = Set<PredName>
//           First world * All worlds * Accessibility relation
type KripkeModel = Map<int, World*Set<int>>

type WorldID = int
type Transition = Set<PredName> * WorldID
type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>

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

let applyAxiom ((gamma, delta) : CRIPSequent) : (Formula list) option =
  let delta_only_atoms = List.fold (fun b f -> b && (isAtom f)) true delta

  let gamma' = List.filter (fun f -> not (isAtomicImplication f)) gamma
  let gamma'_only_atoms = List.fold (fun b f -> b && (isAtom f)) true gamma'
  let gamma_no_bot = List.fold (fun b f -> match f with Bot -> false | _ -> b) true gamma
  let gamma'_delta_disjoint = isDisjoint delta gamma'
  let ps = List.filter (fun f -> isAtomicImplication f) gamma |> List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f))
  let gamma'_no_p = isDisjoint gamma' ps
  if gamma_no_bot&&delta_only_atoms&&gamma'_only_atoms&&gamma'_delta_disjoint&&gamma'_no_p
  then Some gamma'
  else None

let tryRule1 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Con (A, B) -> Some ((A::B::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule1' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Con (A, B) -> Some ((A::B::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule2 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Con (A, B) -> Some (gamma,  (A::(List.removeAt i delta)))
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

let tryRule2' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Con (A, B) -> Some (gamma,  (A::(List.removeAt i delta)))
    | _ -> None
  ) delta
  |> List.filter Option.isSome
  |> List.map Option.get
  
let tryRule3 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Con (A, B) -> Some (gamma,  (B::(List.removeAt i delta)))
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

let tryRule3' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Con (A, B) -> Some (gamma,  (B::(List.removeAt i delta)))
    | _ -> None
  ) delta
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule4 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Dis (A, B) -> Some ((A::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule4' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Dis (A, B) -> Some ((A::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule5 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Dis (A, B) -> Some ((B::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule5' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Dis (A, B) -> Some ((B::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule6 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Dis (A, B) -> Some (gamma, (A::B::(List.removeAt i delta)))
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

let tryRule6' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Dis (A, B) -> Some (gamma, (A::B::(List.removeAt i delta)))
    | _ -> None
  ) delta
  |> List.filter Option.isSome
  |> List.map Option.get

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

let tryRule7' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Imp (p, B) when (isAtom p) && List.contains p gamma -> Some (B::(List.removeAt i gamma), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule8 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp (Dis (C, D), B) -> Some (((Imp (C, B))::(Imp (D, B))::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule8' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Imp (Dis (C, D), B) -> Some (((Imp (C, B))::(Imp (D, B))::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule9 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp (Con (C, D), B) -> Some ((Imp(C, Imp(D, B))::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule9' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Imp (Con (C, D), B) -> Some ((Imp(C, Imp(D, B))::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule10 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp(Imp(C, D), B) -> Some ((B::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let tryRule10' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) list =
  List.mapi (fun i f ->
    match f with
    | Imp(Imp(C, D), B) -> Some ((B::(List.removeAt i gamma)), delta)
    | _ -> None
  ) gamma
  |> List.filter Option.isSome
  |> List.map Option.get

let tryRule11' ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp(A,B) -> Some ((A::gamma), B :: List.removeAt i delta)
      | _ -> None
    else res_opt
  ) None (List.indexed delta)

// let rec disprove ((gamma, delta) : CRIPSequent) : CRIP option =
//   let axiom = applyAxiom (gamma, delta)
//   let r1 = tryRule1 (gamma, delta)
//   let r2 = tryRule2 (gamma, delta)
//   let r3 = tryRule3 (gamma, delta)
//   let r4 = tryRule4 (gamma, delta)
//   let r5 = tryRule5 (gamma, delta)
//   let r6 = tryRule6 (gamma, delta)
//   let r7 = tryRule7 (gamma, delta)
//   let r8 = tryRule8 (gamma, delta)
//   let r9 = tryRule9 (gamma, delta)
//   let r10 = tryRule10 (gamma, delta)

//   if Option.isSome axiom then
//     let w =
//       Option.get axiom
//       |> List.map (fun f -> match f with Pred (pn,_) -> Some pn | _ -> None)
//       |> List.filter Option.isSome
//       |> List.map Option.get
//       |> Set.ofList
//     Some (Axiom w)
//     // Some Axiom
//   elif Option.isSome r1 then
//     // let (gamma', delta') = Option.get r1
//     // disprove (gamma', delta') |> Option.map R1
//     r1 |> Option.get |> disprove |> Option.map R1
//   elif Option.isSome r2 then
//     // let (gamma', delta') = Option.get r2
//     match r2 |> Option.get |> disprove |> Option.map R2 with
//     | None -> r3 |> Option.get |> disprove |> Option.map R3
//       // let (gamma', delta') = Option.get r3
//       // disprove (gamma', delta') |> Option.map R3
//     | ret -> ret
//     // R2 (disprove (gamma', delta'))
//   elif Option.isSome r4 then
//     // let (gamma', delta') = Option.get r4
//     match r4 |> Option.get |> disprove |> Option.map R4 with
//     | None -> r5 |> Option.get |> disprove |> Option.map R5
//     | ret  -> ret
//   elif Option.isSome r6 then
//     r6 |> Option.get |> disprove |> Option.map R6
//   elif Option.isSome r7 then
//     r7 |> Option.get |> disprove |> Option.map R7
//   elif Option.isSome r8 then
//     r8 |> Option.get |> disprove |> Option.map R8
//   elif Option.isSome r9 then
//     r9 |> Option.get |> disprove |> Option.map R9
//   else
//     //R11
//     let (delta_implications_LHS_RHS, delta) =
//       List.fold (fun (di, d) f ->
//         match f with
//         | Imp (A, B) -> ((A, B)::di, d)
//         | _ -> (di, f::d)
//       ) ([],[]) delta
//     let gamma' = gamma
//     let (gamma_nested_implications, gamma) =
//       List.fold (fun (ni, g) (i, f) ->
//         match f with
//         | Imp (Imp (C, D), B) -> ((i, (C, D, B))::ni, g)
//         | _ -> (ni, f::g)
//       ) ([], []) (List.indexed gamma')
//     // Every formula in Gamma is either atomic or an atomic implication and
//     let gamma_either_atomic_implication_or_atom = List.fold (fun b f -> b && ((isAtom f) || (isAtomicImplication f))) true gamma
//     let gamma_atomic_implications = List.filter (fun f -> isAtomicImplication f) gamma
//     let gamma_atoms = List.filter (fun f -> isAtom f) gamma
//     let ps_of_atomic_implication = List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f)) gamma_atomic_implications
//     // none of the antecedents of the atomic implications are equal to any of the atomic formulae
//     let gamma_contains_no_atom_of_atomic_implication = isDisjoint gamma_atoms ps_of_atomic_implication
    
//     // Delta contains only atomic formula
//     let all_delta_atomic = List.fold (fun b f -> b && (isAtom f)) true delta

//     // Gamma and Delta are disjoint
//     let isDeltaGammaDisjoint = isDisjoint gamma delta

//     // OWN HEURISTIC: Gamma must not contain Bot
//     // let gamma_contains_no_bot = List.fold (fun b f -> b && (if f = Bot then false else true)) true gamma
//     // let gamma_no_bot = List.fold (fun b f -> match f with Bot -> false | _ -> b) true gamma
    
//     if gamma_either_atomic_implication_or_atom && gamma_contains_no_atom_of_atomic_implication && all_delta_atomic && isDeltaGammaDisjoint && ((delta_implications_LHS_RHS.Length+gamma_nested_implications.Length) > 0) then // && gamma_contains_no_bot then
//       let cdb_imp_proofs_opt =
//         List.fold (fun res_opt_list (i, (Ci, Di, Bi)) ->
//           match res_opt_list with
//           | Some p_lst ->
//             let gammai = List.removeAt i gamma' 
//             disprove ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
//             |> Option.map (fun p -> p::p_lst) 
//           | None -> None
//         ) (Some []) gamma_nested_implications
//       let res =
//         match cdb_imp_proofs_opt with
//         | Some cdb_imp_proofs ->
//           let ef_imp_proofs_opt =
//             List.fold (fun res_opt_list (E, F) ->
//               match res_opt_list with
//               | Some p_lst ->
//                 disprove (E::gamma', [F])
//                 |> Option.map (fun p -> p::p_lst) 
//               | None -> None
//             ) (Some []) delta_implications_LHS_RHS
//           match ef_imp_proofs_opt with
//           | Some ef_imp_proofs ->
//             let w =
//               gamma_atoms
//               |> List.map (fun f -> match f with Pred (pn,_) -> Some pn | _ -> None)
//               |> List.filter Option.isSome
//               |> List.map Option.get
//               |> Set.ofList
//             Some (R11 (cdb_imp_proofs, ef_imp_proofs, w))
//           | None -> None
//         | None -> None
//       match res with
//       | None ->
//         if Option.isSome r10 then r10 |> Option.get |> disprove |> Option.map R10
//         else None
//       | _ -> res
//     elif Option.isSome r10 then r10 |> Option.get |> disprove |> Option.map R10
//     else None

let rec disprove_alternative ((gamma, delta) : CRIPSequent) : CRIP option =
  
  let try_else_next (try_rule : CRIPSequent -> CRIP option) (crip_opt: CRIP Option) =
    match crip_opt with
    | Some _ -> crip_opt
    | None -> try_rule (gamma, delta)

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

  let simple_try_rule (rule: CRIP -> CRIP) try_rule (gamma, delta) =
    try_rule (gamma, delta)
    |> Option.map disprove_alternative
    |> Option.flatten
    |> Option.map rule

  let simple_try_rule' (rule: CRIP -> CRIP) try_rule (gamma, delta) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | Some _ -> result
        | None -> disprove_alternative (delta, gamma)
      ) None
    |> Option.map rule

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
    let gamma_either_atomic_implication_or_atom = List.fold (fun b f -> b && ((isAtom f) || (isAtomicImplication f))) true gamma
    let gamma_atomic_implications = List.filter (fun f -> isAtomicImplication f) gamma
    let gamma_atoms = List.filter (fun f -> isAtom f) gamma
    let ps_of_atomic_implication = List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f)) gamma_atomic_implications
    // none of the antecedents of the atomic implications are equal to any of the atomic formulae
    let gamma_contains_no_atom_of_atomic_implication = isDisjoint gamma_atoms ps_of_atomic_implication
    let gamma_contains_no_bot = List.fold (fun acc f -> match f with Bot -> acc && false | _ -> acc ) true gamma_atoms
    // Delta contains only atomic formula
    let all_delta_atomic = List.fold (fun b f -> b && (isAtom f)) true delta

    // Gamma and Delta are disjoint
    let isDeltaGammaDisjoint = isDisjoint gamma delta

    // OWN HEURISTIC: Gamma must not contain Bot
    if gamma_either_atomic_implication_or_atom && gamma_contains_no_atom_of_atomic_implication && all_delta_atomic && isDeltaGammaDisjoint && gamma_contains_no_bot then //&& ((delta_implications_LHS_RHS.Length+gamma_nested_implications.Length) > 0) then // && gamma_contains_no_bot then
      let cdb_imp_proofs_opt =
        List.fold (fun res_opt_list (i, (Ci, Di, Bi)) ->
          match res_opt_list with
          | Some p_lst ->
            let gammai = List.removeAt i gamma' 
            disprove_alternative ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
            |> Option.map (fun p -> p::p_lst) 
          | None -> None
        ) (Some []) gamma_nested_implications
      match cdb_imp_proofs_opt with
      | Some cdb_imp_proofs ->
        let ef_imp_proofs_opt =
          List.fold (fun res_opt_list (E, F) ->
            match res_opt_list with
            | Some p_lst ->
              disprove_alternative (E::gamma', [F])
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

  // tryAxiom (gamma, delta)
  // |> try_else_next (simple_try_rule R1   tryRule1)
  // |> try_else_next (simple_try_rule R2   tryRule2)
  // |> try_else_next (simple_try_rule R3   tryRule3)
  // |> try_else_next (simple_try_rule R4   tryRule4)
  // |> try_else_next (simple_try_rule R5   tryRule5)
  // |> try_else_next (simple_try_rule R6   tryRule6)
  // |> try_else_next (simple_try_rule R7   tryRule7)
  // |> try_else_next (simple_try_rule R8   tryRule8)
  // |> try_else_next (simple_try_rule R9   tryRule9)
  // |> try_else_next (simple_try_rule R10  tryRule10)
  // // |> try_else_next (simple_try_rule R11' tryRule11')
  // |> try_else_next tryRule11
  
  tryAxiom (gamma, delta)
  |> try_else_next (simple_try_rule' R1   tryRule1')
  |> try_else_next (simple_try_rule' R2   tryRule2')
  |> try_else_next (simple_try_rule' R3   tryRule3')
  |> try_else_next (simple_try_rule' R4   tryRule4')
  |> try_else_next (simple_try_rule' R5   tryRule5')
  |> try_else_next (simple_try_rule' R6   tryRule6')
  |> try_else_next (simple_try_rule' R7   tryRule7')
  |> try_else_next (simple_try_rule' R8   tryRule8')
  |> try_else_next (simple_try_rule' R9   tryRule9')
  |> try_else_next (simple_try_rule' R10  tryRule10')
  // |> try_else_next (simple_try_rule R11' tryRule11')
  |> try_else_next tryRule11

let mapUnion (m1 : Map<'A, Set<'B>>) (m2 : Map<'A, Set<'B>>) : Map<'A, Set<'B>> =
  Map.fold (fun m k vs ->
    match Map.tryFind k m with
    | Some vs' -> Map.add k (Set.union vs vs') m
    | None -> Map.add k vs m
  ) m1 m2

// let mapUnion2 (m1 : Map<'A, (Set<'B>> * 'C)) (m2 : Map<'A, (Set<'B>> * 'C)) : Map<'A, (Set<'B> * 'C)> =
//   Map.fold (fun m k vs ->
//     match Map.tryFind k m with
//     | Some vs' -> Map.add k (Set.union vs vs') m
//     | None -> Map.add k vs m
//   ) m1 m2

let reflexiveClosure (relations : KripkeModel) : KripkeModel =
  Map.map (fun w_num (world, neighbors) -> (world, Set.add w_num neighbors))  relations

let transitiveClosure (relations : KripkeModel) : KripkeModel =

  let transitiveClosureStep relations =
    Map.fold (fun m w_num (w, neighbors) ->
      let neighbors' =
        Set.fold (fun neighbors' neighbor ->
          match Map.tryFind neighbor m with
          | Some (_, neighbors'') -> Set.union neighbors'' neighbors'
          | None -> neighbors'
        ) Set.empty neighbors
        |> Set.union neighbors
      Map.add w_num (w, neighbors') m
    ) relations relations

  let rec helper (relations : KripkeModel) : KripkeModel =
    let relations' = transitiveClosureStep relations
    if relations' = relations then relations
    else helper relations'
  helper relations

let makeCounterModel (disproof : CRIP) : KripkeModel =
  let mutable world_counter = 0
  let newWorldNum () =
    world_counter <- world_counter + 1
    world_counter - 1
  let rec makeCounterModelHelper (disproof : CRIP) relations : int*KripkeModel = 
    match disproof with
    | Axiom w ->
      let w_num = newWorldNum ()
      (w_num, (Map.add w_num (w, Set.empty) relations))
    | R1 p | R2 p | R3 p | R4 p | R5 p | R6 p | R7 p | R8 p | R9 p | R10 p | R11' p -> makeCounterModelHelper p relations
    | R11 (pKs, pK's, w) ->
      let w_num = newWorldNum ()
      let (children, relations') =
        List.fold (fun (children, relations) p ->
          let (child_num, relations') = makeCounterModelHelper p relations
          (Set.add child_num children, relations')
        ) (Set.empty, relations) (pKs@pK's)
      (w_num, Map.add w_num (w, children) relations')
  let (w1, relations) = makeCounterModelHelper disproof Map.empty
  relations |> reflexiveClosure |> transitiveClosure

// type WorldID = int
// type Transition = Set<PredName> * WorldID
// type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>

//------------------------------------------------------------------------------------------------------------------------
// let makeCounterModel' (disproof : CRIP) : KripkeModel' =
//   let mutable world_counter = 0
//   let newWorldNum () =
//     world_counter <- world_counter + 1
//     world_counter - 1
  
//   let makeCounterModelHelper' from_world atoms disproof : Map<WorldID, Set<Transition>> =
//     match disproof with
//     | Axiom w ->
//       let w_num = newWorldNum ()
//       Map.singleton from_world (Set.singleton (w_num, Set.difference w atoms))
//     | R1 p | R2 p | R3 p | R4 p | R5 p | R6 p | R7 p | R8 p | R9 p | R10 p | R11' p -> makeCounterModelHelper' from_world atoms p
//     | R11 (pKs, pK's, w) ->
//       let w_num = newWorldNum ()
//       let atoms' = ...
//       let transitions =
//         List.fold (fun transitions p ->
//           let transitions' = makeCounterModelHelper' w_num atoms' p
//           match Map.tryFind 
//           Set.union transitions transitions'
//         ) (Set.empty) (pKs@pK's)
//       (w_num, Map.add w_num (w, children) relations')
//------------------------------------------------------------------------------------------------------------------------  

let makeCounterModel' (disproof : CRIP) : KripkeModel' * int =
  let mutable world_counter = 0
  let newWorldNum () =
    world_counter <- world_counter + 1
    world_counter - 1
  
  let rec makeCounterModelHelper' cur_world atoms relations disproof : KripkeModel' =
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

let checkFormulaInWorld (relations : KripkeModel) (f : Formula) : bool =
  // printfn "BEGINNING CHECKING: %s" (ppFormula f)
  let rec checkFormulaInWorldHelper (w_num : int)  (f : Formula) : bool =
    let cf = checkFormulaInWorldHelper w_num
    let cfw = checkFormulaInWorldHelper
    match f with
    | Top ->
      // printfn "Top : true"
      true
    | Bot ->
      // printfn "Bot : false"
      false
    | Pred (pn, _) ->
      // printfn "%s in %A : %b" pn w (Set.contains pn w)
      let (w, _) = Map.find w_num relations
      Set.contains pn w
    | Con (f1, f2) -> (cf f1) && (cf f2)
    | Dis (f1, f2) -> (cf f1) || (cf f2)
    | Imp (f1, f2) ->
      // printfn "CHECKING IMP %s" (ppFormula f) 
      let (_, neighbors) = Map.find w_num relations
      //let ws = Map.find w relations
      Set.forall (fun u_num -> 
        // printfn "Doing world %A" u
        ((not (cfw u_num f1)) || (cfw u_num f2))) neighbors
    | Neg f ->
      let (_, neighbors) = Map.find w_num relations
      Set.forall (fun u_num -> not (cfw u_num f)) neighbors
    | All _ | Exi _ | Eq _ -> failwith "Can't check first-order formulas!"
  checkFormulaInWorldHelper 0 f


// type WorldID = int
// type Transition = Set<PredName> * WorldID
// type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>

let rec checkFormulaInModel (((cur_world, atoms), relations) : KripkeModel')  (f : Formula) : bool =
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
(*
Kripke semantics for propositional IL (cf. WP)
  - Set of worlds W, pre-ordered by <=. (Think of a tree)
  - In each world w, an atomic propositon may or may not hold, written w ||- p.
  - If p holds in w, it must also hold in all future worlds:
    if w ||- p and u >= w, then u ||- p (monotonicity)
  - Generalize ||- to formulas, by induction on syntax:
    - w ||- ⊤       always
    - w ||- ⊥       never
    - w ||- A ∧ B   iff  (w ||- A) ∧ (w ||- B)
    - w ||- A ∨ B   iff  (w ||- A) ∨ (w ||- B)
    - w ||- A -> B  iff  forall u >= w. (u ||- A) -> (u ||- B)
    - w ||- ~A      iff  forall u >= w. ~(u ||- A)
  - If W contains exactly one world, this coincides with truth-table semantics
  - Theorem: if w ||- A and u >= w then u ||- A
     (ie. monotonicity principle generalizes to formulas)
  - Theorem: (|-IL A) iff w ||- A in all finite Kripke models.
    - For a finite set of atomic propositions, there can only
      be finitely many distnict models, because once a proposition
      becomes true, it must remain true.
*)

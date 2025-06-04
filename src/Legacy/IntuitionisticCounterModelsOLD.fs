module IntuitionisticCounterModels

open ProofSyntax
//open System.Collections.Generic.

type World = Set<PredName>
//           First world * All worlds * Accessibility relation
type KripkeModel = Map<int, World*Set<int>>

// type PredName = string

type WorldID = int
type Transition = Set<PredName> * WorldID
type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>

type TimeLine = List<Set<PredName>>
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

type CripOption = SomeProof of CRIP | NoneProof | ImposibleProof

let toCripOption crip_opt =
  match crip_opt with
  | Some c -> SomeProof c
  | None -> NoneProof

let fromCripOption crip_opt =
  match crip_opt with
  | SomeProof c -> Some c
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

let applyAxiom ((gamma, delta) : CRIPSequent) : (Formula list) option =
  let delta_only_atoms () = List.fold (fun b f -> b && (isAtom f)) true delta

  let gamma' = List.filter (fun f -> not (isAtomicImplication f)) gamma
  let gamma'_only_atoms () = List.fold (fun b f -> b && (isAtom f)) true gamma'
  let gamma_no_bot () = List.fold (fun b f -> match f with Bot -> false | _ -> b) true gamma
  let gamma'_delta_disjoint () = isDisjoint delta gamma'
  let ps () = List.filter (fun f -> isAtomicImplication f) gamma |> List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f))
  let gamma'_no_p () = isDisjoint gamma' (ps ())
  if (gamma_no_bot ()) && (delta_only_atoms ()) && (gamma'_only_atoms ()) && (gamma'_delta_disjoint ()) && (gamma'_no_p ())
  then Some gamma'
  else None

let rec boolAndFoldCutOff (func : bool -> 'A -> bool) (acc : bool) (lst : List<'A>)  =
  match lst with
  | elm::rst -> 
    if func acc elm then boolAndFoldCutOff func acc rst
    else false
  | [] -> acc
let applyAxiom_v2 ((gamma, delta) : CRIPSequent) : (Formula list) option =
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
    applyAxiom_v2 (gamma, delta)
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
  let try_else_next_v2 (try_rule : CRIPSequent -> CripOption) (crip_opt: CripOption) =
    match crip_opt with
    | NoneProof -> try_rule (gamma, delta)
    | _ -> crip_opt
  let simple_try_rule_v2 (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    let fits = try_rule (gamma, delta)
    match fits with
    | Some _ ->
      match fits |> Option.map disprove_alternative|> Option.flatten|> Option.map rule with
      | Some crip -> SomeProof crip
      | None -> ImposibleProof
    | None -> NoneProof

  let simple_try_rule_v3 (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    try_rule (gamma, delta)
    |> Option.map disprove_alternative
    |> Option.flatten
    |> Option.map rule
    |> toCripOption
  let simple_try_rule' (rule: CRIP -> CRIP) try_rule (gamma, delta) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | Some _ -> result
        | None -> disprove_alternative (delta, gamma)
      ) None
    |> Option.map rule

  let simple_try_rule'_v2 (rule: CRIP -> CRIP) try_rule ((gamma, delta) : CRIPSequent) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | Some _ -> result
        | None -> disprove_alternative (delta, gamma)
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

  // 1,6,7,9,8,2,3,4,5,11',10,11 (axiom?)
  tryAxiom (gamma, delta)
  |> try_else_next (simple_try_rule R1   tryRule1)
  |> try_else_next (simple_try_rule R6   tryRule6)
  |> try_else_next (simple_try_rule R7   tryRule7)
  |> try_else_next (simple_try_rule R9   tryRule9)
  |> try_else_next (simple_try_rule R8   tryRule8)
  |> try_else_next (simple_try_rule R2   tryRule2)
  |> try_else_next (simple_try_rule R3   tryRule3)
  |> try_else_next (simple_try_rule R4   tryRule4)
  |> try_else_next (simple_try_rule R5   tryRule5)
  |> try_else_next (simple_try_rule R11' tryRule11')
  |> try_else_next (simple_try_rule' R10  tryRule10') // Try all applications of rule10 (since it is not invertible?)
  |> try_else_next tryRule11
  // tryAxiom (gamma, delta) |> toCripOption
  // |> try_else_next_v2  (simple_try_rule_v2 R1   tryRule1)
  // |> try_else_next_v2  (simple_try_rule_v2 R6   tryRule6)
  // |> try_else_next_v2  (simple_try_rule_v2 R7   tryRule7)
  // |> try_else_next_v2  (simple_try_rule_v2 R9   tryRule9)
  // |> try_else_next_v2  (simple_try_rule_v2 R8   tryRule8)
  // |> try_else_next_v2  (simple_try_rule_v3 R2   tryRule2)
  // |> try_else_next_v2  (simple_try_rule_v2 R3   tryRule3)
  // |> try_else_next_v2  (simple_try_rule_v3 R4   tryRule4) 
  // |> try_else_next_v2  (simple_try_rule_v2 R5   tryRule5)
  // |> try_else_next_v2  (simple_try_rule_v3 R11' tryRule11')
  // |> try_else_next_v2  (simple_try_rule'_v2 R10  tryRule10') // Try all applications of rule10 (since it is not invertible?)
  // |> try_else_next_v2  (fun arg -> tryRule11 arg |> toCripOption) 
  // |> fromCripOption
  // Logic goal
  // if R1, R6, R7, R8 or R9 matches but fails end search
  // try the rest

// START: TRYING ITERATIVE DEEPENING
let rec disprove_deepening_step depth ((gamma, delta) : CRIPSequent) : CRIP option =
  let dp_step_min1 =
    // printfn "INTERNAL RECURSIVE CALL"
    disprove_deepening_step (depth - 1)

  let try_else_next (try_rule : CRIPSequent -> CRIP option) (crip_opt: CRIP Option) =
    match crip_opt with
    | Some _ -> crip_opt
    | None -> try_rule (gamma, delta)
  
  let try_else_next_v2 (try_rule : CRIPSequent -> CripOption) (crip_opt: CripOption) =
    match crip_opt with
    | NoneProof -> try_rule (gamma, delta)
    | _ -> crip_opt

  let tryAxiom ((gamma, delta) : CRIPSequent) : CRIP option =
    applyAxiom_v2 (gamma, delta)
    |> 
    Option.map (fun gamma' -> 
      gamma'
      |> List.filter (fun f -> match f with Pred _ -> true | _ -> false)
      |> List.map (fun f -> match f with Pred (pn,_) -> pn | _ -> failwithf "All none predicate formula should be filtered out before this.")
      |> Set.ofList
      |> Axiom
    )

  let simple_try_rule (rule: CRIP -> CRIP) try_rule ((gamma, delta) : CRIPSequent) : CRIP Option =
    try_rule (gamma, delta)
    |> Option.map dp_step_min1
    |> Option.flatten
    |> Option.map rule

  let simple_try_rule_v2 (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    let fits = try_rule (gamma, delta)
    match fits with
    | Some _ ->
      match fits |> Option.map dp_step_min1|> Option.flatten|> Option.map rule with
      | Some crip -> SomeProof crip
      | None -> ImposibleProof
    | None -> NoneProof

  let simple_try_rule_v3 (rule: CRIP -> CRIP) (try_rule : CRIPSequent -> Option<CRIPSequent>) ((gamma, delta) : CRIPSequent) : CripOption =
    try_rule (gamma, delta)
    |> Option.map dp_step_min1
    |> Option.flatten
    |> Option.map rule
    |> toCripOption

  let simple_try_rule'_v2 (rule: CRIP -> CRIP) try_rule ((gamma, delta) : CRIPSequent) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | Some _ -> result
        | None -> dp_step_min1 (delta, gamma)
      ) None
    |> Option.map rule
    |> toCripOption

  let simple_try_rule' (rule: CRIP -> CRIP) try_rule ((gamma, delta) : CRIPSequent) =
    try_rule (gamma, delta)
    |> 
      List.fold (fun result (delta, gamma) ->
        match result with
        | Some _ -> result
        | None -> dp_step_min1 (delta, gamma)
      ) None
    |> Option.map rule

  // let tryRule11 (gamma, delta) =
  //   let delta_implications_LHS_RHS, delta =
  //     List.fold (fun (di, d) f ->
  //       match f with
  //       | Imp (A, B) -> ((A, B)::di, d)
  //       | _ -> (di, f::d)
  //     ) ([],[]) delta
  //   let gamma' = gamma
  //   let gamma_nested_implications, gamma =
  //     List.fold (fun (ni, g) (i, f) ->
  //       match f with
  //       | Imp (Imp (C, D), B) -> ((i, (C, D, B))::ni, g)
  //       | _ -> (ni, f::g)
  //     ) ([], []) (List.indexed gamma')
  //   // Every formula in Gamma is either atomic or an atomic implication and
  //   let gamma_either_atomic_implication_or_atom = List.fold (fun b f -> b && ((isAtom f) || (isAtomicImplication f))) true gamma
  //   let gamma_atomic_implications = List.filter (fun f -> isAtomicImplication f) gamma
  //   let gamma_atoms = List.filter (fun f -> isAtom f) gamma
  //   let ps_of_atomic_implication = List.map (fun f -> match f with Imp (p, _) -> p | _ -> failwithf "Only expected implications but was %s" (ppFormula f)) gamma_atomic_implications
  //   // none of the antecedents of the atomic implications are equal to any of the atomic formulae
  //   let gamma_contains_no_atom_of_atomic_implication = isDisjoint gamma_atoms ps_of_atomic_implication
  //   let gamma_contains_no_bot = List.fold (fun acc f -> match f with Bot -> acc && false | _ -> acc ) true gamma_atoms
  //   // Delta contains only atomic formula
  //   let all_delta_atomic = List.fold (fun b f -> b && (isAtom f)) true delta

  //   // Gamma and Delta are disjoint
  //   let isDeltaGammaDisjoint = isDisjoint gamma delta

  //   // OWN HEURISTIC: Gamma must not contain Bot
  //   if gamma_either_atomic_implication_or_atom && gamma_contains_no_atom_of_atomic_implication && all_delta_atomic && isDeltaGammaDisjoint then //&& gamma_contains_no_bot then //&& ((delta_implications_LHS_RHS.Length+gamma_nested_implications.Length) > 0) then // && gamma_contains_no_bot then
  //     let cdb_imp_proofs_opt =
  //       List.fold (fun res_opt_list (i, (Ci, Di, Bi)) ->
  //         match res_opt_list with
  //         | Some p_lst ->
  //           let gammai = List.removeAt i gamma' 
  //           dp_step_min1 ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
  //           |> Option.map (fun p -> p::p_lst) 
  //         | None -> None
  //       ) (Some []) gamma_nested_implications
  //     match cdb_imp_proofs_opt with
  //     | Some cdb_imp_proofs ->
  //       let ef_imp_proofs_opt =
  //         List.fold (fun res_opt_list (E, F) ->
  //           match res_opt_list with
  //           | Some p_lst ->
  //             dp_step_min1 (E::gamma', [F])
  //             |> Option.map (fun p -> p::p_lst) 
  //           | None -> None
  //         ) (Some []) delta_implications_LHS_RHS
  //       match ef_imp_proofs_opt with
  //       | Some ef_imp_proofs ->
  //         let w =
  //           gamma_atoms
  //           |> List.map (fun f -> match f with Pred (pn,_) -> Some pn | _ -> None)
  //           |> List.filter Option.isSome
  //           |> List.map Option.get
  //           |> Set.ofList
  //         Some (R11 (cdb_imp_proofs, ef_imp_proofs, w))
  //       | None -> None
  //     | None -> None
  //   else None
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
            dp_step_min1 ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
            |> Option.map (fun p -> p::p_lst) 
          | None -> None
        ) (Some []) gamma_nested_implications
      match cdb_imp_proofs_opt with
      | Some cdb_imp_proofs ->
        let ef_imp_proofs_opt =
          List.fold (fun res_opt_list (E, F) ->
            match res_opt_list with
            | Some p_lst ->
              dp_step_min1 (E::gamma', [F])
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
  
  if depth <= 0 then None
  else
  //   tryAxiom (gamma, delta)
  //   |> try_else_next (simple_try_rule R1   tryRule1)
  //   |> try_else_next (simple_try_rule R6   tryRule6)
  //   |> try_else_next (simple_try_rule R7   tryRule7)
  //   |> try_else_next (simple_try_rule R9   tryRule9)
  //   |> try_else_next (simple_try_rule R8   tryRule8)
  //   |> try_else_next (simple_try_rule R2   tryRule2)
  //   |> try_else_next (simple_try_rule R3   tryRule3)
  //   |> try_else_next (simple_try_rule R4   tryRule4)
  //   |> try_else_next (simple_try_rule R5   tryRule5)
  //   |> try_else_next (simple_try_rule R11' tryRule11')
  //   |> try_else_next (simple_try_rule' R10  tryRule10') // Try all applications of rule10 (since it is not invertible?)
  //   |> try_else_next tryRule11
    tryAxiom (gamma, delta) |> toCripOption
    |> try_else_next_v2  (simple_try_rule_v2 R1   tryRule1)
    |> try_else_next_v2  (simple_try_rule_v2 R6   tryRule6)
    |> try_else_next_v2  (simple_try_rule_v2 R7   tryRule7)
    |> try_else_next_v2  (simple_try_rule_v2 R9   tryRule9)
    |> try_else_next_v2  (simple_try_rule_v2 R8   tryRule8)
    |> try_else_next_v2  (simple_try_rule_v3 R2   tryRule2)
    |> try_else_next_v2  (simple_try_rule_v2 R3   tryRule3)
    |> try_else_next_v2  (simple_try_rule_v3 R4   tryRule4) 
    |> try_else_next_v2  (simple_try_rule_v2 R5   tryRule5)
    |> try_else_next_v2  (simple_try_rule_v3 R11' tryRule11')
    |> try_else_next_v2  (simple_try_rule'_v2 R10  tryRule10') // Try all applications of rule10 (since it is not invertible?)
    |> try_else_next_v2  (fun arg -> tryRule11 arg |> toCripOption) 
    |> fromCripOption
    


let disprove_iterative_deepening ((gamma, delta) : CRIPSequent) : CRIP option =
  let max_depth = 500
  let rec helper cur_depth =
    match disprove_deepening_step cur_depth (gamma, delta) with
    | None ->
      if cur_depth >= max_depth then
        printfn "Could not (CRIP) disprove this before max depth (%i): %s =/=> %s" max_depth (String.concat ", " (List.map ppFormula gamma)) (String.concat ", " (List.map ppFormula delta))
        None
      else
        // printfn "Further deepening"
        printf "\rDepth is now %i" cur_depth
        helper (cur_depth + 1)
    | Some cm -> Some cm
  helper 10
// END: TRYING ITERATIVE DEEPENING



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

type WorldTree = B of Set<PredName> * Set<WorldTree>

let rec ppWorldTree (B (atoms, wts)) =
  sprintf "{%s}(%s)" (String.concat ", " atoms) (String.concat ", " (Set.map ppWorldTree wts))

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

let rec makeCounterModelWorldTree (disproof : CRIP) : WorldTree =
  match disproof with
  | Axiom atoms -> B (atoms, Set.empty)
  | R1 dp | R2 dp | R3 dp | R4 dp | R5 dp | R6 dp | R7 dp | R8 dp | R9 dp | R10 dp | R11' dp -> makeCounterModelWorldTree dp
  | R11 (pKs, pK's, atoms) ->
    B (atoms, List.map makeCounterModelWorldTree (pKs@pK's) |> Set.ofList)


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
    (Set.fold (fun b (B (atoms', subtrees')) ->
      let subtree = B (Set.union atoms atoms', subtrees')
      b && checkFormulaInWorldTree subtree f)
    true subtrees)
    // (Set.fold (fun b subtree -> b && checkFormulaInWorldTree subtree f) true subtrees)
    // ( // For all > part
    //   match Map.tryFind cur_world relations with
    //   | Some trans ->
    //     Set.fold (fun b (new_atoms, next_world) ->
    //       b && (checkFormulaInModel ((next_world, Set.union atoms new_atoms), relations) f)
    //     ) true trans
    //   | None -> true
    // )
  | Neg f' ->
    (not (cf f'))
    &&
    (Set.fold (fun b (B (atoms', subtrees')) ->
      let subtree = B (Set.union atoms atoms', subtrees')
      b && checkFormulaInWorldTree subtree f)
    true subtrees)
    // (Set.fold (fun b subtree -> b && checkFormulaInWorldTree subtree f) true subtrees)
    // ( // For all > part
    //   match Map.tryFind cur_world relations with
    //   | Some trans ->
    //     Set.fold (fun b (new_atoms, next_world) ->
    //       b && (checkFormulaInModel ((next_world, Set.union atoms new_atoms), relations) f)
    //     ) true trans
    //   | None -> true
    // )
  | All _ | Exi _ | Eq  _ -> failwith "Can't check first-order formulas!"










let powerset (s : Set<'A>) : Set<Set<'A>> =
  Set.fold (fun acc elem ->
    Set.union (Set.map (fun subset -> Set.add elem subset) acc) acc
  ) (Set.singleton Set.empty) s

// let rec helperFun1 (all_children : Set<WorldTree>) (n : int) : Set<Set<WorldTree>> =
//   if n = 1 then Set.map Set.singleton all_children
//   let minus1 = helperFun1 all_children (n-1)
//   Set.fold (fun (all: Set<Set<WorldTree>>) (child : WorldTree) ->
//     Set.fold (fun (all: Set<Set<WorldTree>>) (child_Set_minus_1 : Set<WorldTree>) -> 
//       if Set.contains child child_Set_minus_1 then all
//       else Set.add (Set.add child child_Set_minus_1) all
//     ) all minus1
//   ) Set.empty all_children

let rec helperFun2 (kombi : List<Set<WorldTree>>) : Set<Set<WorldTree>> = 
  match kombi with
  | [] -> Set.empty
  | elm::[] -> Set.singleton elm
  | elm::rst -> 
    let rst_handled = helperFun2 rst
    Set.fold (fun acc world_tree ->
      Set.fold (fun acc world_tree_set ->
        if Set.contains world_tree world_tree_set then acc
        else Set.add (Set.add world_tree world_tree_set) acc
      ) acc rst_handled
    ) Set.empty elm


let listToMultiset (lst : 'A list) : Map<'A, int> =
  List.fold (fun m i ->
    match Map.tryFind i m with
    | Some num -> Map.add i (num+1) m
    | None -> Map.add i 1 m
  ) Map.empty lst

let addElemToMultiset (elem : 'A) (multi_set : Map<'A, int>) : Map<'A, int> =
  match Map.tryFind elem multi_set with
  | Some num -> Map.add elem (num+1) multi_set
  | None -> Map.add elem 1 multi_set


// This will make all models with PRECISELY #num_worlds number of worlds!
let rec makePrecAllModels atoms num_worlds : Set<WorldTree> =
  // What can this world's possibel predicates be P(atoms).
  let possible_world_atoms = powerset atoms
  Set.fold (fun world_tree_set world_atoms ->
    let possible_children_atoms = atoms - world_atoms
    List.fold (fun world_tree_set num_branches ->
      // Handle case 0 and 1 separately
      if num_branches = 0 && num_worlds = 1 then Set.add (B (world_atoms, Set.empty)) world_tree_set
      elif num_branches = 0 then world_tree_set
      elif num_branches = 1 then
        let all_children = makePrecAllModels possible_children_atoms (num_worlds - 1)
        Set.fold (fun wt_set child_world_tree ->
          let (B (child_atoms, _)) = child_world_tree
          if child_atoms = world_atoms then wt_set //In the case where both the world atoms and child atoms is empty we don't want to do it!
          else Set.add (B (world_atoms, Set.singleton child_world_tree)) wt_set
        ) world_tree_set all_children
      else
        let all_children_map = 
          List.fold (fun map size ->
            let a_c = 
              let all = makePrecAllModels possible_children_atoms size
              if (Set.count world_atoms) = 0 then
                Set.filter (fun wt ->
                  match wt with
                  | B (atoms, _) when (Set.count atoms) = 0 -> false
                  | _ -> true
                ) all
              else all
            Map.add size a_c map
          ) Map.empty (List.init (num_worlds-num_branches) (fun i -> i + 1))
        
        //CHATGBT-start
        /// Generate all multisets of i positive integers summing to n
        let rec multisetsSumToNoZero n i =
          if i = 0 then
            if n = 0 then Set.singleton Map.empty else Set.empty
          else
            // All elements must be at least 1
            [1..(n - i + 1)]
            |> List.collect (fun x ->
                multisetsSumToNoZero (n - x) (i - 1)
                |> Set.toList
                |> List.map (fun multi_set -> addElemToMultiset x multi_set) // (fun tail -> x :: tail)
            )
            |> Set.ofList
            // |> Set.map listToMultiset
        //CHATGBT-end
        let kombis = multisetsSumToNoZero (num_worlds-1) num_branches //Alle kombinationer

        Set.fold (fun world_tree_set kombi_multi_set ->
          let kombi' =
            Map.fold (fun kombi' num_world_in_child k ->
              let all_children_with_num_worlds = Map.find num_world_in_child all_children_map
              List.init k (fun _ -> all_children_with_num_worlds) @ kombi'
            ) [] kombi_multi_set //List.map (fun i -> Map.find i all_children_map) kombi_list
          let kombi_len = Map.fold (fun cnt num_world_in_child number -> cnt + num_world_in_child * number) 0 kombi_multi_set
          if not (kombi_len = (num_worlds-1)) then failwith "kombi_len not equal (num_worlds-1)"
          //find all sets of sets of Worldtrees containing num_branches of world_trees
          
          Set.fold (fun world_tree_set children_set -> 
            Set.add (B (world_atoms, children_set)) world_tree_set
          ) world_tree_set (helperFun2 kombi')        
        ) world_tree_set kombis
        
    ) world_tree_set (List.init num_worlds id) // Iterate over the number of outgoing edges: 0...num_worlds-1
  ) Set.empty possible_world_atoms
  
let rec makeAllModels atoms num_worlds : Set<WorldTree> =
  List.fold (fun acc num_worlds' -> Set.union acc (makePrecAllModels atoms num_worlds')) Set.empty (List.init (num_worlds) (fun i -> i + 1))

let makeAllModelsForAtoms atoms =
  let rec makeAllModelsForAtoms_helper num_worlds =
    let models_for_num_worlds = makePrecAllModels atoms num_worlds
    if models_for_num_worlds = Set.empty then Set.empty
    else Set.union models_for_num_worlds (makeAllModelsForAtoms_helper (num_worlds + 1))
  makeAllModelsForAtoms_helper 1

let translateWorldTreeToCounterModel world_tree : int * KripkeModel' =
  //type WorldTree = B of Set<PredName> * Set<WorldTree>
  //type Transition = Set<PredName> * WorldID
  //type KripkeModel' = (WorldID * Set<PredName>) * Map<WorldID, Set<Transition>>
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

let kripkeCounterModelToTimeLines (kripke_model' : KripkeModel') : TimeLine Set = 
  let (world_id, preds), transition_map = kripke_model'
  let rec helper (cur_wid : int) (current_time_line: TimeLine) : TimeLine Set =
    match Map.tryFind cur_wid transition_map with
    | Some transitions_set ->
      Set.fold (fun time_line_set (preds, new_wid)->
        Set.union (helper new_wid (preds::current_time_line)) time_line_set
      ) Set.empty transitions_set
    | None -> Set.singleton current_time_line
  let current_time_line = [preds]
  helper world_id current_time_line
  |> Set.map List.rev

let timeLinesToKripkeModel (timelines : Set<TimeLine>) =
  let mutable worldid = 0
  let rec timelineToWorldTree rest_of_timeline =
    match rest_of_timeline with
    | [] -> Set.empty
    | p_set::p_sets -> Set.singleton (B (p_set, (timelineToWorldTree p_sets)))
  
  B ((Set.minElement timelines)[0],
      Set.fold (fun wts timeline ->
        match timeline with
        | [] | _::[] -> wts
        | first_p_set::rest_of_timeline -> Set.union (timelineToWorldTree rest_of_timeline) wts
      ) Set.empty timelines
  )
  |> translateWorldTreeToCounterModel

let generateAllTimeLines (preds : Set<PredName>) : Set<TimeLine> =
  let canWorldBeAdded pred_set time_line =
    not (List.exists (fun pred_set' -> 
      Set.intersect pred_set pred_set' <> Set.empty
    ) time_line)
    && (not (pred_set = Set.empty) || time_line.Length <= 1)
  let power_set = powerset preds
  let work_queue = new System.Collections.Generic.Queue<TimeLine>()
  let mutable result_set : Set<TimeLine>= Set.empty
  Set.iter (fun pred_set -> work_queue.Enqueue([pred_set])) power_set
  while work_queue.Count > 0 do
    let cur_time_line = work_queue.Dequeue()
    Set.iter (fun pred_set -> 
      let timeline' = pred_set::cur_time_line
      if canWorldBeAdded pred_set cur_time_line && not (work_queue.Contains timeline' || Set.contains timeline' result_set) then
        work_queue.Enqueue(timeline')
    ) power_set
    result_set <- Set.add cur_time_line result_set
  result_set <- Set.map List.rev result_set
  printfn "There are %i timelines" result_set.Count
  result_set

let makeAllKripkeModels (preds : Set<PredName>) : Set<int * KripkeModel'> =
  let time_lines = generateAllTimeLines preds
  // printfn "%A" time_lines
  let time_line_map = 
    Set.fold (fun time_line_map' time_line ->
    match time_line with
    | [] -> failwith "Time line can't be empty!"
    | start::_ -> 
      match Map.tryFind start time_line_map' with
      | Some time_line_set ->
        Set.add time_line time_line_set
      | None -> Set.singleton time_line
      |> Map.add start
      <| time_line_map'
    ) Map.empty time_lines
  Map.fold (fun krip_set start time_line_set ->
    powerset time_line_set
    |> Set.remove Set.empty
    |> Set.map timeLinesToKripkeModel
    |> Set.union krip_set
  ) Set.empty time_line_map
  // |> 
  // Set.filter (fun (int, ((wid,start_set), transition_map)) -> 
  //   match Map.tryFind wid transition_map with 
  //   | Some transition_set ->
  //     not (Set.forall (fun (pred_set, _) -> pred_set = Set.empty) transition_set)
  //     // if transition_set.Count = 1 then
  //     //   not (Set.exists (fun (pred_set, _) -> pred_set = Set.empty) transition_set)
  //     // else true
  //   | None -> true
  // )

module IntuitionisticCounterModels

open ProofSyntax

type World = Set<PredName>
//           First world * All worlds * Accessibility relation
type KripkeModel = World * Set<World> * Map<World, Set<World>>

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

type CRIPSequent = (Formula list) * (Formula list)


let isDisjoint gamma delta = (Set.intersect (Set.ofList gamma) (Set.ofList delta)) = Set.empty

let isAtom (f : Formula) : bool =
  match f with
  // | Top | Bot | Pred _ -> true
  | Top | Bot | Pred _ -> true
  | _ -> false

let isAtomicImplication (f : Formula) : bool =
  match f with
  | Imp (A, B) when isAtom A -> true
  | _ -> false

let isNestedImplication (f : Formula) : bool =
  match f with
  | Imp (Imp (C, D), B) -> true
  | _ -> false
//let rec negFreeFormula =
// let listNoneFold folder_fun gamma delta =
//   List.fold (fun res_opt (i, f) ->
//     if Option.isNone res_opt then folder_fun f gamma delta i
//     else res_opt
//   ) None (List.indexed lst)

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

let tryRule10 ((gamma, delta) : CRIPSequent) : (Formula list * Formula list) option =
  // let folder f gamma delta i = 
  //   match f with
  //   | Imp(Imp(C, D), B) -> Some ((B::(List.removeAt i gamma)), delta)
  //   | _ -> None
  // listNoneFold f gamma delta
  List.fold (fun res_opt (i, f) ->
    if Option.isNone res_opt then
      match f with
      | Imp(Imp(C, D), B) -> Some ((B::(List.removeAt i gamma)), delta)
      | _ -> None
    else res_opt
  ) None (List.indexed gamma)

let rec disprove ((gamma, delta) : CRIPSequent) : CRIP option =
  let axiom = applyAxiom (gamma, delta)
  let r1 = tryRule1 (gamma, delta)
  let r2 = tryRule2 (gamma, delta)
  let r3 = tryRule3 (gamma, delta)
  let r4 = tryRule4 (gamma, delta)
  let r5 = tryRule5 (gamma, delta)
  let r6 = tryRule6 (gamma, delta)
  let r7 = tryRule7 (gamma, delta)
  let r8 = tryRule8 (gamma, delta)
  let r9 = tryRule9 (gamma, delta)
  let r10 = tryRule10 (gamma, delta)

  if Option.isSome axiom then
    let w =
      Option.get axiom
      |> List.map (fun f -> match f with Pred (pn,_) -> Some pn | _ -> None)
      |> List.filter Option.isSome
      |> List.map Option.get
      |> Set.ofList
    Some (Axiom w)
    // Some Axiom
  elif Option.isSome r1 then
    // let (gamma', delta') = Option.get r1
    // disprove (gamma', delta') |> Option.map R1
    r1 |> Option.get |> disprove |> Option.map R1
  elif Option.isSome r2 then
    // let (gamma', delta') = Option.get r2
    match r2 |> Option.get |> disprove |> Option.map R2 with
    | None -> r3 |> Option.get |> disprove |> Option.map R3
      // let (gamma', delta') = Option.get r3
      // disprove (gamma', delta') |> Option.map R3
    | ret -> ret
    // R2 (disprove (gamma', delta'))
  elif Option.isSome r4 then
    // let (gamma', delta') = Option.get r4
    match r4 |> Option.get |> disprove |> Option.map R4 with
    | None -> r5 |> Option.get |> disprove |> Option.map R5
    | ret  -> ret
  elif Option.isSome r6 then
    r6 |> Option.get |> disprove |> Option.map R6
  elif Option.isSome r7 then
    r7 |> Option.get |> disprove |> Option.map R7
  elif Option.isSome r8 then
    r8 |> Option.get |> disprove |> Option.map R8
  elif Option.isSome r9 then
    r9 |> Option.get |> disprove |> Option.map R9
  else
    //R11
    let (delta_implications_LHS_RHS, delta) =
      List.fold (fun (di, d) f ->
        match f with
        | Imp (A, B) -> ((A, B)::di, d)
        | _ -> (di, f::d)
      ) ([],[]) delta
    let gamma' = gamma
    let (gamma_nested_implications, gamma) =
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
    
    // Delta contains only atomic formula
    let all_delta_atomic = List.fold (fun b f -> b && (isAtom f)) true delta

    // Gamma and Delta are disjoint
    let isDeltaGammaDisjoint = isDisjoint gamma delta
    if gamma_either_atomic_implication_or_atom && gamma_contains_no_atom_of_atomic_implication && all_delta_atomic && isDeltaGammaDisjoint && ((delta_implications_LHS_RHS.Length+gamma_nested_implications.Length) > 0) then
      let cdb_imp_proofs_opt =
        List.fold (fun res_opt_list (i, (Ci, Di, Bi)) ->
          match res_opt_list with
          | Some p_lst ->
            let gammai = List.removeAt i gamma'
            disprove ((Imp (Di, Bi))::(Ci)::gammai, [Di]) 
            |> Option.map (fun p -> p::p_lst) 
            // match disprove ((Imp (Di, Bi))::(Ci)::gammi, [Di]) with
            // | Some p -> Some (p::p_lst)
            // | None -> None
          | None -> None
        ) (Some []) gamma_nested_implications
      let res =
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
      match res with
      | None ->
        if Option.isSome r10 then r10 |> Option.get |> disprove |> Option.map R10
        else None
      | _ -> res
    elif Option.isSome r10 then r10 |> Option.get |> disprove |> Option.map R10
    else None

// let makeCounterModel ((gamma, delta) : CRIPSequent) (disproof : CRIP) : KripkeModel =
//   let rec makeCounterModelHelper ((gamma, delta) : CRIPSequent) (disproof : CRIP) worlds relations last_world : KripkeModel =
//     match disproof with
//     | Axiom ->
//       let gamma = List.filter isAtom gamma
//       let w = Set.ofList gamma
//       (w, Set.add w worlds, relations)
//     | R1 _ | R2 _ | R3 _ | R4 _ | R5 _ | R6 _ | R7 _ | R8 _ | R9 _ | R10 _ ->
//      // MAKE ONE FOR EACH
//     | R11 (_, _) ->
//       let worldKs =

//       let worldK's =
//         let gamma' = gamma
//         let (e_fs, delta) =
//           List.fold (fun (e_fs, delta) f ->
//             match f with
//             | Imp e_f -> (e_f::e_fs, delta)
//             | f -> (e_fs, f::delta)
//           ) ([], []) delta

//       let worldKsAndK's = Set.union worldKs worldK's
//       let w = List.filter isAtom gamma |> Set.ofList
//       let new_worlds = Set.add w worlds |> Set.union worldKsAndK's
//       let new_relations = Map.add w worldKsAndK's relations
//       (w, new_worlds, new_relations)

let mapUnion (m1 : Map<'A, Set<'B>>) (m2 : Map<'A, Set<'B>>) : Map<'A, Set<'B>> =
  Map.fold (fun m k vs ->
    match Map.tryFind k m with
    | Some vs' -> Map.add k (Set.union vs vs') m
    | None -> Map.add k vs m
  ) m1 m2


let reflexiveClosure (worlds : Set<World>) (relations : Map<World, Set<World>>) : Map<World, Set<World>> =
  Set.fold (fun m w ->
    match Map.tryFind w m with
    | Some ws -> Map.add w (Set.add w ws) m
    | None -> Map.add w (Set.singleton w) m
  ) relations worlds

let transitiveClosure (relations : Map<World, Set<World>>) : Map<World, Set<World>> =
  let transitiveClosureStep relations =
    Map.fold (fun m w ws ->
      let ws' =
        Set.fold (fun ws' w' ->
          match Map.tryFind w' m with
          | Some ws'' -> Set.union ws' ws''
          | None -> ws'
        ) Set.empty ws
        |> Set.union ws
      Map.add w ws' m
    ) relations relations

  let rec helper (relations : Map<World, Set<World>>) : Map<World, Set<World>> =
    let relations' = transitiveClosureStep relations
    if relations' = relations then relations
    else helper relations'
  helper relations



let makeCounterModel (disproof : CRIP) : KripkeModel =
  let rec makeCounterModelHelper (disproof : CRIP) worlds relations : KripkeModel = 
    match disproof with
    | Axiom w -> (w, Set.add w worlds, relations)
    | R1 p | R2 p | R3 p | R4 p | R5 p | R6 p | R7 p | R8 p | R9 p | R10 p -> makeCounterModelHelper p worlds relations
    | R11 (pKs, pK's, w) ->
      let (worldsK_K', worlds', relations') =
        List.fold (fun (ws, worlds, relations) p ->
          let (w, worlds', relations') = makeCounterModelHelper p worlds relations
          
          (Set.add w ws, worlds', mapUnion relations relations')
        ) (Set.empty, worlds, relations) (pKs@pK's)
      let final_worlds = Set.add w worlds'
      let final_relations =
        match Map.tryFind w relations' with
        | Some vs -> Map.add w (Set.union vs worldsK_K') relations'
        | None -> Map.add w worldsK_K' relations'
      (w, final_worlds, final_relations)
  let (w1, worlds, relations) = makeCounterModelHelper disproof Set.empty Map.empty
  (w1, worlds, relations |> reflexiveClosure worlds |> transitiveClosure)


let checkFormulaInWorld ((w1, worlds, relations) : KripkeModel) (f : Formula) : bool =
  // printfn "BEGINNING CHECKING: %s" (ppFormula f)
  let rec checkFormulaInWorldHelper (w : World)  (f : Formula) : bool =
    let cf = checkFormulaInWorldHelper w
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
      Set.contains pn w
    | Con (f1, f2) -> (cf f1) && (cf f2)
    | Dis (f1, f2) -> (cf f1) || (cf f2)
    | Imp (f1, f2) ->
      // printfn "CHECKING IMP %s" (ppFormula f) 
      let ws = Map.find w relations
      Set.forall (fun u -> 
        // printfn "Doing world %A" u
        ((not (cfw u f1)) || (cfw u f2))) ws
      //(not (cf f1)) || (cf f2)
    | Neg f ->
      let ws = Map.find w relations
      Set.forall (fun u -> not (cfw u f)) ws
      // not (cf f)
    | All _ | Exi _ | Eq _ -> failwith "Can't check first-order formulas!"
  checkFormulaInWorldHelper w1 f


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
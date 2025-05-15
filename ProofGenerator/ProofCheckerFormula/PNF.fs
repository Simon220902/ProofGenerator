module PNF

open ProofSyntax
open OccursFreeIn
open Substitute
open CNF
open PNFMacros
open ProofNormalization
open ProofChecker
let rec pickNewName taken name =
    if Set.contains name taken then pickNewName taken (name + "'")
    else name

let rec extractTakenNamesP proof =
    match proof with
    | TopI
    | Assumption _ -> Set.empty
    | ConE1 p1 
    | DisI1 (p1, _) 
    | DisI2 (_, p1)
    | NegI  (_, p1)
    | PBC  (_, p1)
    | ImpI  ((_, _), p1)
    | BotE  (p1, _)
    | ConE2 p1 -> extractTakenNamesP p1
    | ImpE  (p1, p2)
    | NegE  (p1, p2)
        | Cut   (p1, (_,_,p2))
    | ConI  (p1, p2) -> Set.union (extractTakenNamesP p1) (extractTakenNamesP p2)
    | DisE  (p1, (_, p2), (_, p3)) -> Set.unionMany (List.map extractTakenNamesP [p1;p2;p3])
    | ExiE (_, p1, (vn, p2)) -> Set.add vn (Set.union (extractTakenNamesP p1) (extractTakenNamesP p2))
    | ExiI (_, p1, t, vn) -> Set.add vn (Set.union (extractTakenNamesP p1) (extractVariablesTerm t))
    | AllE  (p1, t) ->  Set.union (extractTakenNamesP p1) (extractVariablesTerm t)
    | AllI  ((vn1, p1), vn2) -> Set.union (Set.ofList [vn1; vn2]) (extractTakenNamesP p1) 
    | EqI   t -> extractVariablesTerm t         
    | EqE   ((_, vn), p1, p2) -> 
        Set.add vn (Set.union (extractTakenNamesP p1) (extractTakenNamesP p2))

let renameQuantifiers f =
    let free_vars = freeVars f
    let mutable taken_names = Set.empty
    let rec rQ f =
        match f with
        | Top | Bot | Pred _ | Eq _ -> f
        | Neg f1 -> Neg (rQ f1)
        | Con (f1, f2) -> Con(rQ f1, rQ f2)
        | Dis (f1, f2) -> Dis(rQ f1, rQ f2)
        | Imp (f1, f2) -> Imp(rQ f1, rQ f2)
        | All (v_name, f1) -> 
            if Set.contains v_name free_vars || Set.contains v_name taken_names then
                let new_name = pickNewName (Set.union free_vars taken_names) v_name
                taken_names <- Set.add new_name taken_names
                All (new_name, substitute (Var new_name) v_name f1 |> rQ)
            else 
                taken_names <- Set.add v_name taken_names
                All (v_name, rQ f1)
        | Exi (v_name, f1) -> 
            if Set.contains v_name free_vars || Set.contains v_name taken_names then
                let new_name = pickNewName (Set.union free_vars taken_names) v_name
                taken_names <- Set.add new_name taken_names
                Exi (new_name, substitute (Var new_name) v_name f1 |> rQ)
            else 
                taken_names <- Set.add v_name taken_names
                Exi (v_name, rQ f1)
    rQ f

let renameQuantifiersProof f_cur f_goal proof : Proof =
    let assumptions = match proof with Assumption name -> Set.singleton name | _ -> getAssumptions proof
    
    let base_assump_name =
        let rec findBaseName (base_name : string) : string =
            if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false assumptions 
            then findBaseName (base_name + "'")
            else base_name
        findBaseName "Assumption_rename"
    
    let mutable assump_count = 1
    let newAssumptionName () = 
        let n = sprintf "%s%i" base_assump_name assump_count
        assump_count <- assump_count + 1
        n
    
    let active_variables : Set<string> = 
        Set.union (extractVariables f_cur) (extractTakenNamesP proof)

    let base_v_name =
        let rec findBaseName (base_name : string) : string =
            if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false active_variables 
            then findBaseName (base_name + "'")
            else base_name
        findBaseName "x_rename"

    let mutable var_count = 1
    let newVariableName () = 
        let n = sprintf "%s%i" base_v_name var_count
        var_count <- var_count + 1
        n
    
    let rec renameQuantifiersEqProof proof f_cur f_goal =
        match f_cur, f_goal with
        | _ when f_cur = f_goal -> proof
        | Top, Top -> proof
        | Bot, Top -> proof
        | Pred _, Pred _ -> proof
        | Neg f1, Neg f1' -> 
            let DisE_assump1 = newAssumptionName ()
            let DisE_assump2 = newAssumptionName ()
            let disE_proof1 = 
                let bot_proof = NegE (renameQuantifiersEqProof (Assumption DisE_assump1) f1' f1, proof)
                BotE (bot_proof, Neg f1')
            let disE_proof2 = Assumption DisE_assump2
            DisE (LEM f1', (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
        | Con (f1, f2), Con (f1', f2') ->
            ConI (renameQuantifiersEqProof (ConE1 proof) f1 f1', renameQuantifiersEqProof (ConE2 proof) f2 f2')
        | Dis (f1, f2), Dis (f1', f2') ->
            let DisE_assump1 = newAssumptionName ()
            let DisE_assump2 = newAssumptionName ()
            let disE_proof1 = DisI1(renameQuantifiersEqProof (Assumption DisE_assump1) f1 f1', f2')
            let disE_proof2 = DisI2(f1', renameQuantifiersEqProof (Assumption DisE_assump2) f2 f2')
            DisE (proof, (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
        | Imp (f1, f2), Imp (f1', f2') ->
            let ImpI_assump = newAssumptionName ()
            ImpI((ImpI_assump, f1'), renameQuantifiersEqProof (ImpE (proof, renameQuantifiersEqProof (Assumption ImpI_assump) f1' f1)) f2 f2')
        | All (v_name, f1), All (v_name', f1') ->
            let v_name'' = newVariableName () 
            let f1_sub = substitute (Var v_name'') v_name f1
            let f1'_sub = substitute (Var v_name'') v_name f1'
            AllI((v_name'', renameQuantifiersEqProof (AllE(proof, Var v_name'')) f1_sub f1'_sub), v_name')
        | Exi (v_name, f1), Exi (v_name', f1') ->
            let ExiE_assump = newAssumptionName ()
            let v_name'' = newVariableName () 
            let f1_sub = substitute (Var v_name'') v_name f1
            let f1'_sub = substitute (Var v_name'') v_name f1'
            ExiE (ExiE_assump, proof, (v_name'', ExiI (f1', renameQuantifiersEqProof (Assumption ExiE_assump) f1_sub f1'_sub, Var v_name'', v_name')))
        | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

    renameQuantifiersEqProof proof f_cur f_goal
let rec toPNF f =
    match f with
    | Neg f1 -> 
        match toPNF f1 with
        | Exi (vn, f1') -> All (vn, toPNF (Neg f1'))
        | All (vn, f1') -> Exi (vn, toPNF (Neg f1'))
        | _ -> f
    | Con (f1, f2) -> // We assume the universe is not empty (and therefore disregard the mild condition)
        match f1, f2 with
        | Exi (vn, f1'), f2' -> toPNF (Exi (vn, Con (f1', f2')))
        | All (vn, f1'), f2' -> toPNF (All (vn, Con (f1', f2')))
        | f1', Exi (vn, f2') -> toPNF (Exi (vn, Con (f1', f2')))
        | f1', All (vn, f2') -> toPNF (All (vn, Con (f1', f2')))
        | _ -> 
            match toPNF f1, toPNF f2 with
            | Exi (vn, f1'), f2' -> toPNF (Exi (vn, Con (f1', f2')))
            | All (vn, f1'), f2' -> toPNF (All (vn, Con (f1', f2')))
            | f1', Exi (vn, f2') -> toPNF (Exi (vn, Con (f1', f2')))
            | f1', All (vn, f2') -> toPNF (All (vn, Con (f1', f2')))
            | _ -> f
    | Dis (f1, f2) ->
        match f1, f2 with
        | Exi (vn, f1'), f2' -> toPNF (Exi (vn, Dis (f1', f2')))
        | All (vn, f1'), f2' -> toPNF (All (vn, Dis (f1', f2')))
        | f1', Exi (vn, f2') -> toPNF (Exi (vn, Dis (f1', f2')))
        | f1', All (vn, f2') -> toPNF (All (vn, Dis (f1', f2')))
        | _ ->
            match toPNF f1, toPNF f2 with
            | Exi (vn, f1'), f2' -> Exi (vn, toPNF (Dis (f1', f2')))
            | All (vn, f1'), f2' -> All (vn, toPNF (Dis (f1', f2')))
            | f1', Exi (vn, f2') -> Exi (vn, toPNF (Dis (f1', f2')))
            | f1', All (vn, f2') -> All (vn, toPNF (Dis (f1', f2')))
            | _ -> f
    | Imp (f1, f2) ->
        match f1, f2 with
        | Exi (vn, f1'), f2' -> toPNF (All (vn, Imp (f1', f2')))
        | All (vn, f1'), f2' -> toPNF (Exi (vn, Imp (f1', f2')))
        | f1', Exi (vn, f2') -> toPNF (Exi (vn, Imp (f1', f2')))
        | f1', All (vn, f2') -> toPNF (All (vn, Imp (f1', f2')))
        | _ ->
            match toPNF f1, toPNF f2 with
            | Exi (vn, f1'), f2' -> All (vn, toPNF (Imp (f1', f2')))
            | All (vn, f1'), f2' -> Exi (vn, toPNF (Imp (f1', f2')))
            | f1', Exi (vn, f2') -> Exi (vn, toPNF (Imp (f1', f2')))
            | f1', All (vn, f2') -> All (vn, toPNF (Imp (f1', f2')))
            | _ -> f
    | All (vn, f1) -> All (vn, toPNF f1)
    | Exi (vn, f1) -> Exi (vn, toPNF f1)
    | Top | Bot | Pred _ | Eq _ -> f

let rec isVarIntroduced v_target f =
    let isVarIn = isVarIntroduced v_target
    match f with
    | Top | Bot| Pred _ | Eq _ -> false
    | Neg f1 -> isVarIn f1
    | Con (f1, f2) 
    | Dis (f1, f2) 
    | Imp (f1, f2) -> isVarIn f1 || isVarIn f2
    | Exi (v_name, f1)
    | All (v_name, f1) -> if v_name = v_target then true else isVarIn f1

let rec removeAllExi v_target f =
    let remAllExi = removeAllExi v_target
    match f with
    | Top | Bot| Pred _ | Eq _ -> f
    | Neg f1 -> Neg (remAllExi f1)
    | Con (f1, f2) -> Con (remAllExi f1, remAllExi f2)
    | Dis (f1, f2) -> Dis (remAllExi f1, remAllExi f2)
    | Imp (f1, f2) -> Imp (remAllExi f1, remAllExi f2)
    | Exi (v_name, f1) 
    | All (v_name, f1) when v_target = v_name -> f1
    | Exi (v_name, f1) -> Exi (v_name, remAllExi f1)
    | All (v_name, f1) -> All (v_name, remAllExi f1)

let pnfProof to_or_from renamed_f pnf_f proof : Proof =
    let assumptions = 
        match proof with Assumption name -> Set.singleton name | _ -> getAssumptions proof
    
    let base_assump_name =
        let rec findBaseName (base_name : string) : string =
            if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false assumptions 
            then findBaseName (base_name + "'")
            else base_name
        findBaseName "Assumption"
    
    let mutable assump_count = 1
    let newAssumptionName () = 
        let n = sprintf "%s%i" base_assump_name assump_count
        assump_count <- assump_count + 1
        n
    
    let active_variables : Set<string> = 
        Set.union (extractVariables renamed_f) (extractTakenNamesP proof)

    let base_v_name =
        let rec findBaseName (base_name : string) : string =
            if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false active_variables 
            then findBaseName (base_name + "'")
            else base_name
        findBaseName "x_pnf"

    let mutable var_count = 1
    let newVariableName () = 
        let n = sprintf "%s%i" base_v_name var_count
        var_count <- var_count + 1
        n

    let rec toPnfEqProof f_cur f_goal proof : Proof = 
        // printfn "toPnfEqProof: %s to %s" (ppFormula f_cur) (ppFormula f_goal)
        match f_cur, f_goal with
        | _ when f_cur = f_goal -> proof
        | Eq _, Eq _
        | Pred _, Pred _ -> proof
        | Neg f1,  _ ->
            match f1 with
            | All (v_name, f1') -> 
                let new_var_name = newVariableName ()
                let reformed_proof = negAll f_cur (newAssumptionName (), newAssumptionName ()) new_var_name proof
                toPnfEqProof (Exi (v_name, Neg f1')) f_goal reformed_proof
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                negExi f_cur (newAssumptionName ()) new_var_name proof
                |> toPnfEqProof (All (v_name, Neg f1')) f_goal
            | _ -> 
                let f1' = toPNF f1
                let assump_n1 = newAssumptionName ()
                let assump_n2 = newAssumptionName ()
                let disE_proof1 = BotE (NegE (fromPnfEqProof f1' f1 (Assumption assump_n1), proof), Neg f1')
                let disE_proof2 = Assumption assump_n2
                DisE (LEM f1', (assump_n1, disE_proof1), (assump_n2, disE_proof2))
                |> toPnfEqProof (Neg f1') f_goal
        | Con (f1, f2), _ ->
            match f1 with
            | All (v_name, f1') ->
                let new_var_name = newVariableName ()
                conAllLeft f_cur new_var_name proof
                |> toPnfEqProof (All (v_name, Con (f1', f2))) f_goal
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                conExiLeft f_cur (newAssumptionName ()) new_var_name proof
                |> toPnfEqProof (Exi (v_name, Con (f1', f2))) f_goal
            | _->   
                match f2 with
                | All (v_name, f2') ->
                    let new_var_name = newVariableName ()
                    conAllRight f_cur new_var_name proof
                    |> toPnfEqProof (All (v_name, Con (f1, f2'))) f_goal
                | Exi (v_name, f2') -> 
                    let new_var_name = newVariableName ()
                    conExiRight f_cur (newAssumptionName ()) new_var_name proof
                    |> toPnfEqProof (Exi (v_name, Con (f1, f2'))) f_goal
                | _->  
                    let p1 = ConE1 proof
                    let p2 = ConE2 proof
                    let f1_goal = toPNF f1
                    let f2_goal = toPNF f2
                    ConI(toPnfEqProof f1 f1_goal p1, toPnfEqProof f2 f2_goal p2)
                    |> toPnfEqProof (Con (f1_goal, f2_goal)) f_goal
        | Dis (f1, f2), _ ->
            match f1 with
            | All (v_name, f1') ->
                let new_var_name = newVariableName ()
                disAllLeft f_cur (newAssumptionName (), newAssumptionName ()) new_var_name proof
                |> toPnfEqProof (All (v_name, Dis (f1', f2))) f_goal
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                disExiLeft f_cur (newAssumptionName (), newAssumptionName (), newAssumptionName ()) new_var_name proof
                |> toPnfEqProof (Exi (v_name, Dis (f1', f2))) f_goal
            | _-> 
                match f2 with
                | All (v_name, f2') ->
                    let new_var_name = newVariableName ()
                    disAllRight f_cur (newAssumptionName (), newAssumptionName ()) new_var_name proof
                    |> toPnfEqProof (All (v_name, Dis (f1, f2'))) f_goal
                | Exi (v_name, f2') -> 
                    let new_var_name = newVariableName ()
                    disExiRight f_cur (newAssumptionName (), newAssumptionName (), newAssumptionName ()) new_var_name proof
                    |> toPnfEqProof (Exi (v_name, Dis (f1, f2'))) f_goal
                | _-> 
                    let f1' = toPNF f1
                    let f2' = toPNF f2
                    let DisE_assump1 = newAssumptionName ()
                    let DisE_assump2 = newAssumptionName ()
                    let disE_proof1 = DisI1 (toPnfEqProof f1 f1' (Assumption DisE_assump1), f2')
                    let disE_proof2 = DisI2 (f1', toPnfEqProof f2 f2' (Assumption DisE_assump2))
                    DisE (proof, (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
                    |> toPnfEqProof (Dis (f1', f2')) f_goal
        | Imp (f1, f2), _ ->
            match f1 with
            | All (v_name, f1') -> 
                let new_var_name1 = newVariableName ()
                let new_var_name2 = newVariableName ()
                let assumptions = List.init 10 (fun i -> newAssumptionName ())
                impAllLeft f_cur assumptions new_var_name1 new_var_name2 proof
                |> toPnfEqProof (Exi (v_name, Imp (f1', f2))) f_goal
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                impExiLeft f_cur (newAssumptionName ()) new_var_name proof
                |> toPnfEqProof (All (v_name, Imp (f1', f2))) f_goal
            | _->  
                match f2 with
                | All (v_name, f2') -> 
                    let new_var_name = newVariableName ()
                    impAllRight f_cur (newAssumptionName ()) new_var_name proof
                    |> toPnfEqProof (All (v_name, Imp (f1, f2'))) f_goal
                | Exi (v_name, f2') ->
                    let new_var_name1 = newVariableName ()
                    let new_var_name2 = newVariableName ()
                    let assumptions = List.init 11 (fun i -> newAssumptionName ())
                    impExiRight f_cur assumptions new_var_name1 new_var_name2 proof
                    |> toPnfEqProof (Exi (v_name, Imp (f1, f2'))) f_goal
                | _-> 
                    let f1' = toPNF f1
                    let f2' = toPNF f2
                    let ImpI_assump1 = newAssumptionName ()
                    let rec_proof1 = fromPnfEqProof f1' f1 (Assumption ImpI_assump1)
                    let rec_proof2 = toPnfEqProof f2 f2' (ImpE (proof, rec_proof1))
                    ImpI((ImpI_assump1, f1'), rec_proof2)
                    |> toPnfEqProof (Imp (f1', f2')) f_goal
        | All (v_name, f1), All (_, f1') -> 
            let new_var_name = newVariableName ()
            let f1_sub = substitute (Var new_var_name) v_name f1
            let f1'_sub = substitute (Var new_var_name) v_name f1'
            let alli_proof = toPnfEqProof f1_sub f1'_sub (AllE(proof, Var new_var_name))
            AllI((new_var_name, alli_proof), v_name)
        | Exi (v_name, f1), Exi (_, f1') -> 
    
            let ExiE_assump = newAssumptionName ()
            let new_var_name = newVariableName ()
            let f1_sub = substitute (Var new_var_name) v_name f1
            let f1'_sub = substitute (Var new_var_name) v_name f1'
            let rec_proof = toPnfEqProof f1_sub f1'_sub (Assumption ExiE_assump)
            let exiE_proof = ExiI (f1', rec_proof, Var new_var_name, v_name)
            ExiE (ExiE_assump, proof, (new_var_name, exiE_proof))
        | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

    and fromPnfEqProof f_cur f_goal proof : Proof = 
        // printfn "fromPnfEqProof: %s to %s" (ppFormula f_cur) (ppFormula f_goal)
        match f_cur with
        | _ when f_cur = f_goal -> proof
        | All (v_name, f1) -> 
            let v_name' = newVariableName ()
            match f1, f_goal with
            | Eq _, Eq _
            | Pred _, Pred _ -> proof
            | Neg f1', Neg f1'' -> 
                let NegI_assump = newAssumptionName ()
                let ExiE_assump = newAssumptionName ()
                let l1 = proof

                let f1''pnf = toPNF f1''
                let l2 = toPnfEqProof f1'' f1''pnf (Assumption NegI_assump)
                let sub_cur = 
                    match f1''pnf with
                    | Exi (_, f1''') -> substitute (Var v_name') v_name f1'''
                    | _ -> failwith "fail"
                let sub_goal = substitute (Var v_name') v_name f1'
                let l3 = fromPnfEqProof sub_cur sub_goal (Assumption ExiE_assump)
                let l4 = AllE (l1, Var v_name')
                let l5 = NegE (l3, l4)
                let l6 = ExiE (ExiE_assump, l2, (v_name', l5))
                // printfn "f1'': %s" (ppFormula f1'') 
                NegI ((NegI_assump, f1''), l6)
            | Con (f1', f2'), Con (f1'', f2'') ->   
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let l2 = AllE (l1, Var v_name)
                    let l3 = ConE2 l2
                    let l4 = AllE (l1, Var v_name')
                    let l5 = ConE1 l4
                    let f' = All (v_name, f1')
                    let l6 = fromPnfEqProof f' f1'' (AllI ((v_name', l5), v_name))
                    ConI (l6, l3)
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = AllE (l1, Var v_name)
                    let l3 = ConE1 l2
                    let l4 = AllE (l1, Var v_name')
                    let l5 = ConE2 l4
                    let f' = All (v_name, f2')
                    let l6 = fromPnfEqProof f' f2'' (AllI ((v_name', l5), v_name))
                    ConI (l3, l6)
                else failwithf "All cannot be moved in but %s and %s differ" (ppFormula f_cur) (ppFormula f_goal)
            | Dis (f1', f2'), Dis (f1'', f2'') ->
                let DisE1_assump = newAssumptionName ()
                let DisE2_assump = newAssumptionName ()
                let DisE3_assump = newAssumptionName ()
                let DisE4_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let l2 = LEM f2''
                    let l3 = Assumption DisE1_assump
                    let l4 = DisI2 (f1'', l3)
                    let l5 = Assumption DisE2_assump
                    let l6 = AllE (l1, Var v_name')
                    let l7 = Assumption DisE3_assump
                    let l8 = Assumption DisE4_assump
                    let l9 = NegE (l8, l5)
                    let l10 = BotE (l9, substitute (Var v_name') v_name f1')
                    let l11 = DisE (l6, (DisE3_assump, l7), (DisE4_assump, l10))
                    let l12 = fromPnfEqProof (All (v_name, f1')) f1'' (AllI ((v_name', l11), v_name))
                    let l13 = DisI1 (l12, f2'')
                    DisE (l2, (DisE1_assump, l4), (DisE2_assump, l13))
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = LEM f1''
                    let l3 = Assumption DisE1_assump
                    let l4 = DisI1 (l3, f2'')
                    let l5 = Assumption DisE2_assump
                    let l6 = AllE (l1, Var v_name')
                    let l7 = Assumption DisE3_assump
                    let l8 = NegE (l7, l5)
                    let l9 = BotE (l8, substitute (Var v_name') v_name f2')
                    let l10 = Assumption DisE4_assump
                    let l11 = DisE (l6, (DisE3_assump, l9), (DisE4_assump, l10))
                    let l12 = fromPnfEqProof (All (v_name, f2')) f2'' (AllI ((v_name', l11), v_name))
                    let l13 = DisI2 (f1'', l12)
                    DisE (l2, (DisE1_assump, l4), (DisE2_assump, l13))
                else failwith "All cannot be moved in but f_cur not equal f_goal"
            | Imp (f1', f2'), Imp (f1'', f2'') ->
                //find ud af hvor den skal rykkes ind. Ryk den ind og kald rekursivt.
                let ExiE_assump = newAssumptionName ()
                let ImpI_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let f1''pnf = toPNF f1''
                    let l2 = toPnfEqProof f1'' f1''pnf (Assumption ImpI_assump)

                    let sub_cur = 
                        match f1''pnf with
                        | Exi (_, f1''') -> substitute (Var v_name') v_name f1'''
                        | _ -> failwith "fail"
                    let sub_goal = substitute (Var v_name') v_name f1'

                    let l3 = fromPnfEqProof sub_cur sub_goal (Assumption ExiE_assump)
                    let l4 = AllE (l1, Var v_name')
                    let l5 = ImpE (l4, l3)
                    let l6 = ExiE (ExiE_assump, l2, (v_name', l5))
                    ImpI ((ImpI_assump, f1''), l6)
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ImpI_assump
                    let l3 = AllE (l1, Var v_name')
                    let l4 = ImpE (l3, l2)
                    let l5 = fromPnfEqProof (All (v_name, f2')) f2'' (AllI ((v_name', l4), v_name))
                    ImpI ((ImpI_assump, f1'), l5)
                else failwith "All cannot be moved in but f_cur not equal f_goal"
            | All (v_name', f1'), _ 
            | Exi (v_name', f1'), _ ->
                let v_name'' = newVariableName ()
                //recursivt kald x2
                let l1 = proof
                let l2 = AllE (l1, Var v_name'')
                let f1'' = removeAllExi v_name f_goal
                let f1_sub = substitute (Var v_name'') v_name f1
                let f1''_sub = substitute (Var v_name'') v_name f1''
                let l3 = fromPnfEqProof f1_sub f1''_sub l2
                fromPnfEqProof (All (v_name, f1'')) f_goal (AllI ((v_name'', l3), v_name))
            | _ -> failwithf "No pattern matched when meeting All and cur != goal: %s != %s" (ppFormula f_cur) (ppFormula f_goal)
        | Exi (v_name, f1) ->
            let v_name' = newVariableName ()
            match f1, f_goal with
            | Eq _, Eq _
            | Pred _, Pred _ -> proof
            | Neg f1', Neg f1'' -> 
                let NegI_assump = newAssumptionName ()
                let ExiE_assump = newAssumptionName ()
                //ryk den en ind og kald rekursivt 
                let l1 = proof
                let f1''pnf = toPNF f1''
                let l2 = toPnfEqProof f1'' f1''pnf (Assumption NegI_assump)

                let sub_cur = 
                    match f1''pnf with
                    | All (_, f1''') -> substitute (Var v_name') v_name f1'''
                    | _ -> failwith "fail"
                let sub_goal = substitute (Var v_name') v_name f1'

                let l3 = Assumption ExiE_assump
                let l4 = fromPnfEqProof sub_cur sub_goal (AllE (l2, Var v_name'))
                let l5 = NegE (l4, l3)
                let l6 = ExiE (ExiE_assump, l1, (v_name', l5))
                NegI ((NegI_assump, f1''), l6)
            | Con (f1', f2'), Con (f1'', f2'') ->
                let ExiE_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let l3 = ConE1 l2
                    let l4 = fromPnfEqProof (Exi(v_name, f1')) f1'' (ExiI (f1', l3, Var v_name', v_name))
                    let l5 = ConE2 l2
                    let l6 = ConI (l4, l5)
                    ExiE (ExiE_assump, l1, (v_name', l6))
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let l3 = ConE2 l2
                    let l4 = fromPnfEqProof (Exi(v_name, f2')) f2'' (ExiI (f2', l3, Var v_name', v_name))
                    let l5 = ConE1 l2
                    let l6 = ConI (l5, l4)
                    ExiE (ExiE_assump, l1, (v_name', l6))
                else failwith "Exi cannot be moved in but f_cur not equal f_goal"
            | Dis (f1', f2'), Dis (f1'', f2'') ->
                let ExiE_assump = newAssumptionName ()
                let DisE1_assump = newAssumptionName ()
                let DisE2_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let l3 = Assumption DisE1_assump
                    let l4 = fromPnfEqProof (Exi(v_name, f1')) f1'' (ExiI (f1', l3, Var v_name', v_name))
                    let l5 = DisI1 (l4, f2')
                    let l6 = Assumption DisE2_assump
                    let l7 = DisI2 (f1'', l6)
                    let l8 = DisE (l2, (DisE1_assump, l5), (DisE2_assump, l7))
                    ExiE (ExiE_assump, l1, (v_name', l8))
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let l3 = Assumption DisE1_assump
                    let l4 = DisI1 (l3, f2'')
                    let l5 = Assumption DisE2_assump
                    let l6 = fromPnfEqProof (Exi(v_name, f2')) f2''  (ExiI (f2', l5, Var v_name', v_name))
                    let l7 = DisI2 (f1', l6)
                    let l8 = DisE (l2, (DisE1_assump, l4), (DisE2_assump, l7))
                    ExiE (ExiE_assump, l1, (v_name', l8))
                else failwith "Exi cannot be moved in but f_cur not equal f_goal"
            | Imp (f1', f2'), Imp (f1'', f2'') ->
                let ExiE_assump = newAssumptionName ()
                let ImpI_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let f1''pnf = toPNF f1''

                    let sub_cur = 
                        match f1''pnf with
                        | All (_, f1''') -> substitute (Var v_name') v_name f1'''
                        | _ -> failwith "fail"
                    let sub_goal = substitute (Var v_name') v_name f1'

                    let l3 = toPnfEqProof f1'' f1''pnf (Assumption ImpI_assump) 
                    let l4 = fromPnfEqProof sub_cur sub_goal (AllE (l3, Var v_name'))
                    let l5 = ImpE (l2, l4)
                    let l6 = ImpI ((ImpI_assump, f1''), l5)
                    ExiE (ExiE_assump, l1, (v_name', l6))
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ImpI_assump
                    let l3 = Assumption ExiE_assump
                    let l4 = ImpE (l3, l2)
                    let l5 = ExiI (f2', l4, Var v_name', v_name)
                    let l6 = fromPnfEqProof (Exi(v_name, f2')) f2'' (ExiE (ExiE_assump, l1, (v_name', l5)))
                    ImpI ((ImpI_assump, f1'), l6)
                else failwith "Exi cannot be moved in but f_cur not equal f_goal"
            | All (v_name', f1'), _ 
            | Exi (v_name', f1'), _ -> 
                let v_name'' = newVariableName ()
                let ExiE_assump = newAssumptionName ()
                let l1 = proof
                let f1'' = removeAllExi v_name f_goal
                let l2 = Assumption ExiE_assump //  All (v_name', f1')
                let f1_sub = substitute (Var v_name'') v_name f1
                let f1''_sub = substitute (Var v_name'') v_name f1''
                let l3 = fromPnfEqProof f1_sub f1''_sub l2
                let l4 = ExiI (f1'', l3, Var v_name'', v_name)
                fromPnfEqProof (Exi (v_name, f1'')) f_goal (ExiE (ExiE_assump, l1, (v_name'', l4)))
            | _ -> failwithf "No pattern matched when meeting Exi and cur != goal: %s != %s" (ppFormula f_cur) (ppFormula f_goal)
        | _ -> failwithf "Nothing to move in??? from %s to %s" (ppFormula f_cur) (ppFormula f_goal)

    if to_or_from then
        toPnfEqProof renamed_f pnf_f proof
    else 
        fromPnfEqProof pnf_f renamed_f proof

let toPnfProof f_cur f_goal proof = pnfProof true f_cur f_goal proof
let fromPnfProof f_cur f_goal proof = pnfProof false f_goal f_cur proof 
let pnfEquvilenceProof f_non_pnf normalize_bool : (ProofSchema * ProofSchema) =
    let f_pnf = toPNF f_non_pnf
    let pred_fun_arities = extractPredFunArities f_non_pnf
    let antecedents_to = Map.ofList ["Premise", f_non_pnf]
    let antecedents_from = Map.ofList ["Premise", f_pnf]
    let proof_to_renaming : ProofSchema = 
        let p = toPnfProof f_non_pnf f_pnf (Assumption "Premise")
        let ps = (pred_fun_arities, antecedents_to, f_pnf, p)
        if normalize_bool then (pred_fun_arities, antecedents_to, f_pnf, normalizeProof ps)
        else ps

    let proof_from_renaming : ProofSchema = 
        let p = fromPnfProof f_pnf f_non_pnf (Assumption "Premise")
        let ps = (pred_fun_arities, antecedents_from, f_non_pnf, p)
        if normalize_bool then (pred_fun_arities, antecedents_from, f_non_pnf, normalizeProof ps)
        else ps
    (proof_to_renaming, proof_from_renaming)

let rec toPCNF f = 
    match f with
    | Exi (vn, f1) -> Exi (vn, toPCNF f1)
    | All (vn, f1) -> All (vn, toPCNF f1)
    | _            -> putFormulaOnCNFFormula f

let pcnfProof to_or_from pnf_f pcnf_f proof : Proof =
    let assumptions = match proof with Assumption name -> Set.singleton name | _ -> getAssumptions proof
    
    let base_assump_name =
        let rec findBaseName (base_name : string) : string =
            if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false assumptions 
            then findBaseName (base_name + "'")
            else base_name
        findBaseName "Assumption_pcnf"
    
    let mutable assump_count = 1
    let newAssumptionName () = 
        let n = sprintf "%s%i" base_assump_name assump_count
        assump_count <- assump_count + 1
        n
    
    let active_variables : Set<string> = 
        Set.union (extractVariables pnf_f) (extractTakenNamesP proof)

    let base_v_name =
        let rec findBaseName (base_name : string) : string =
            if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false active_variables 
            then findBaseName (base_name + "'")
            else base_name
        findBaseName "x_pcnf"

    let mutable var_count = 1
    let newVariableName () = 
        let n = sprintf "%s%i" base_v_name var_count
        var_count <- var_count + 1
        n
    let rec toPcnfEqProof proof f_cur f_goal =
        match f_cur, f_goal with
        | All (v_name, f1),   All (v_name', f1') -> 
            let v_name' = newVariableName () 
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            AllI((v_name', toPcnfEqProof (AllE(proof, Var v_name')) f1_sub f1'_sub), v_name)
        | Exi (v_name, f1), Exi (v_name', f1') ->
            let v_name' =  newVariableName ()
            let ExiE_assump = newAssumptionName ()
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            let l1 = ExiI (f1', toPcnfEqProof (Assumption ExiE_assump) f1_sub f1'_sub, Var v_name', v_name)
            ExiE (ExiE_assump, proof, (v_name', l1))
        | _ -> 
            let impl_free_formula = implFreeFormula f_cur
            let nnf_formula = NNFFormula impl_free_formula
            let toImplFreeProof = toImplFree f_cur impl_free_formula proof
            let toNNFProof = toNNF impl_free_formula nnf_formula toImplFreeProof
            toCNF nnf_formula f_goal toNNFProof
    let rec fromPcnfEqProof proof f_cur f_goal =
        match f_cur, f_goal with
        | All (v_name, f1),   All (v_name', f1') -> 
            let v_name' = newVariableName () 
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            AllI((v_name', fromPcnfEqProof (AllE(proof, Var v_name')) f1_sub f1'_sub), v_name)
        | Exi (v_name, f1), Exi (v_name', f1') -> 
            // let v_name' =  newVariableName ()
            // let ExiE_assump = newAssumptionName ()
            // let l1 = fromPcnfEqProof (Assumption ExiE_assump) (substitute (Var v_name') v_name f1) (substitute (Var v_name') v_name f1')
            // ExiE (ExiE_assump, proof, (v_name', l1))
            let v_name' =  newVariableName ()
            let ExiE_assump = newAssumptionName ()
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            let l1 = ExiI (f1', fromPcnfEqProof (Assumption ExiE_assump) f1_sub f1'_sub, Var v_name', v_name)
            ExiE (ExiE_assump, proof, (v_name', l1))
        | _ ->
            let impl_free_formula = implFreeFormula f_goal
            let nnf_formula = NNFFormula impl_free_formula
            let fromCNFProof = fromCNF f_cur nnf_formula proof
            let fromNNFProof = fromNNF nnf_formula impl_free_formula fromCNFProof
            fromImplFree impl_free_formula f_goal fromNNFProof

    if to_or_from then
        toPcnfEqProof proof pnf_f pcnf_f
    else 
        fromPcnfEqProof proof pcnf_f pnf_f

let toPcnfProof f_cur f_goal proof = pcnfProof true f_cur f_goal proof
let fromPcnfProof f_cur f_goal proof = pcnfProof false f_goal f_cur proof  

let pcnfEquvilenceProof f normalize_bool : (ProofSchema * ProofSchema) =
    let renamed_quan_f = renameQuantifiers f
    // printfn "renamed_quan_f = %s" (ppFormula renamed_quan_f)
    let pnf_f = toPNF renamed_quan_f
    // printfn "pnf_f = %s" (ppFormula pnf_f)
    let pcnf_f = toPCNF pnf_f
    // printfn "pcnf_f = %s" (ppFormula pcnf_f)

    let pred_fun_arities = extractPredFunArities f

    let proof_to_renaming = renameQuantifiersProof f renamed_quan_f (Assumption "Premise")
    let proof_to_pnf = toPnfProof renamed_quan_f pnf_f proof_to_renaming
    let proof_to_pcnf = toPcnfProof pnf_f pcnf_f proof_to_pnf
     
    let proof_to_pcnf_schema = 
        let antecedents_to_cnf = Map.ofList ["Premise", f]
        let ps = (pred_fun_arities, antecedents_to_cnf, pcnf_f, proof_to_pcnf)
        if normalize_bool then (pred_fun_arities, antecedents_to_cnf, pcnf_f, normalizeProof ps)
        else ps
    printfn ""
    let proof_from_pcnf = fromPcnfProof pcnf_f pnf_f (Assumption "Premise")
    let proof_from_pnf = fromPnfProof pnf_f renamed_quan_f proof_from_pcnf
    let proof_from_renaming = renameQuantifiersProof renamed_quan_f f proof_from_pnf

    let proof_from_pcnf_schema = 
        let antecedents_from_cnf = Map.ofList ["Premise", pcnf_f]
        let ps = (pred_fun_arities, antecedents_from_cnf, f, proof_from_renaming)
        if normalize_bool then (pred_fun_arities, antecedents_from_cnf, f, normalizeProof ps)
        else ps

    (proof_to_pcnf_schema, proof_from_pcnf_schema)
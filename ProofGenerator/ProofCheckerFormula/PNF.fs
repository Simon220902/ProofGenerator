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

let rec findFreeBaseName (taken_names : Set<string>) (base_name : string) : string =
    if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false taken_names 
    then findFreeBaseName taken_names (base_name + "'")
    else base_name

let makeNameIteratorFun (base_name : string) : (unit -> string) =
    let mutable counter = 1
    fun () -> 
        counter <- counter + 1
        sprintf "%s%i" base_name (counter - 1)
let makeAssumptionCreatorFun (proof : Proof) (base_name: string) : (unit -> string) =
    let assumptions = getAssumptions proof
    findFreeBaseName assumptions base_name 
    |> makeNameIteratorFun
let makeVariableCreatorFun (f : Formula) (proof : Proof) (base_name: string) : (unit -> string)= 
    let active_variables = Set.union (extractVariables f) (extractTakenNamesP proof)
    findFreeBaseName active_variables base_name
    |> makeNameIteratorFun

let toRenamedQuantifiers f : Formula * (Proof -> Proof) * (Proof -> Proof) =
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

    let rec renameQuantifiersProof (newAssumptionName, newVariableName) f_cur f_goal proof : Proof =
        let renameQuantifiersProof = renameQuantifiersProof (newAssumptionName, newVariableName)
        match f_cur, f_goal with
        | _ when f_cur = f_goal -> proof
        | Top, Top -> proof
        | Bot, Top -> proof
        | Pred _, Pred _ -> proof
        | Neg f1, Neg f1' -> 
            let DisE_assump1 = newAssumptionName ()
            let DisE_assump2 = newAssumptionName ()
            let disE_proof1 = 
                let bot_proof = NegE (renameQuantifiersProof f1' f1 (Assumption DisE_assump1), proof)
                BotE (bot_proof, Neg f1')
            let disE_proof2 = Assumption DisE_assump2
            DisE (LEM f1', (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
        | Con (f1, f2), Con (f1', f2') ->
            ConI (renameQuantifiersProof f1 f1' (ConE1 proof), renameQuantifiersProof f2 f2' (ConE2 proof))
        | Dis (f1, f2), Dis (f1', f2') ->
            let DisE_assump1 = newAssumptionName ()
            let DisE_assump2 = newAssumptionName ()
            let disE_proof1 = DisI1(renameQuantifiersProof f1 f1' (Assumption DisE_assump1), f2')
            let disE_proof2 = DisI2(f1', renameQuantifiersProof f2 f2' (Assumption DisE_assump2))
            DisE (proof, (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
        | Imp (f1, f2), Imp (f1', f2') ->
            let ImpI_assump = newAssumptionName ()
            ImpI((ImpI_assump, f1'), renameQuantifiersProof f2 f2' (ImpE (proof, renameQuantifiersProof f1' f1 (Assumption ImpI_assump))))
        | All (v_name, f1), All (v_name', f1') ->
            let v_name'' = newVariableName () 
            let f1_sub = substitute (Var v_name'') v_name f1
            let f1'_sub = substitute (Var v_name'') v_name f1'
            AllI((v_name'', renameQuantifiersProof f1_sub f1'_sub (AllE(proof, Var v_name''))), v_name')
        | Exi (v_name, f1), Exi (v_name', f1') ->
            let ExiE_assump = newAssumptionName ()
            let v_name'' = newVariableName () 
            let f1_sub = substitute (Var v_name'') v_name f1
            let f1'_sub = substitute (Var v_name'') v_name f1'
            ExiE (ExiE_assump, proof, (v_name'', ExiI (f1', renameQuantifiersProof f1_sub f1'_sub (Assumption ExiE_assump), Var v_name'', v_name')))
        | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)
    
    let f_renamed = renameQuantifiers f
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_renamed", makeVariableCreatorFun f proof "x_renamed"

    f_renamed, (fun proof -> renameQuantifiersProof (name_funs proof) f f_renamed proof), (fun proof -> renameQuantifiersProof (name_funs proof) f_renamed f proof)

let toPNF  f : Formula * (Proof -> Proof) * (Proof -> Proof) =
    let rec toPNFFormula f =
        match f with
        | Neg f1 -> 
            match toPNFFormula f1 with
            | Exi (vn, f1') -> All (vn, toPNFFormula (Neg f1'))
            | All (vn, f1') -> Exi (vn, toPNFFormula (Neg f1'))
            | _ -> f
        | Con (f1, f2) -> // We assume the universe is not empty (and therefore disregard the mild condition)
            match f1, f2 with
            | Exi (vn, f1'), f2' -> toPNFFormula (Exi (vn, Con (f1', f2')))
            | All (vn, f1'), f2' -> toPNFFormula (All (vn, Con (f1', f2')))
            | f1', Exi (vn, f2') -> toPNFFormula (Exi (vn, Con (f1', f2')))
            | f1', All (vn, f2') -> toPNFFormula (All (vn, Con (f1', f2')))
            | _ -> 
                match toPNFFormula f1, toPNFFormula f2 with
                | Exi (vn, f1'), f2' -> toPNFFormula (Exi (vn, Con (f1', f2')))
                | All (vn, f1'), f2' -> toPNFFormula (All (vn, Con (f1', f2')))
                | f1', Exi (vn, f2') -> toPNFFormula (Exi (vn, Con (f1', f2')))
                | f1', All (vn, f2') -> toPNFFormula (All (vn, Con (f1', f2')))
                | _ -> f
        | Dis (f1, f2) ->
            match f1, f2 with
            | Exi (vn, f1'), f2' -> toPNFFormula (Exi (vn, Dis (f1', f2')))
            | All (vn, f1'), f2' -> toPNFFormula (All (vn, Dis (f1', f2')))
            | f1', Exi (vn, f2') -> toPNFFormula (Exi (vn, Dis (f1', f2')))
            | f1', All (vn, f2') -> toPNFFormula (All (vn, Dis (f1', f2')))
            | _ ->
                match toPNFFormula f1, toPNFFormula f2 with
                | Exi (vn, f1'), f2' -> Exi (vn, toPNFFormula (Dis (f1', f2')))
                | All (vn, f1'), f2' -> All (vn, toPNFFormula (Dis (f1', f2')))
                | f1', Exi (vn, f2') -> Exi (vn, toPNFFormula (Dis (f1', f2')))
                | f1', All (vn, f2') -> All (vn, toPNFFormula (Dis (f1', f2')))
                | _ -> f
        | Imp (f1, f2) ->
            match f1, f2 with
            | Exi (vn, f1'), f2' -> toPNFFormula (All (vn, Imp (f1', f2')))
            | All (vn, f1'), f2' -> toPNFFormula (Exi (vn, Imp (f1', f2')))
            | f1', Exi (vn, f2') -> toPNFFormula (Exi (vn, Imp (f1', f2')))
            | f1', All (vn, f2') -> toPNFFormula (All (vn, Imp (f1', f2')))
            | _ ->
                match toPNFFormula f1, toPNFFormula f2 with
                | Exi (vn, f1'), f2' -> All (vn, toPNFFormula (Imp (f1', f2')))
                | All (vn, f1'), f2' -> Exi (vn, toPNFFormula (Imp (f1', f2')))
                | f1', Exi (vn, f2') -> Exi (vn, toPNFFormula (Imp (f1', f2')))
                | f1', All (vn, f2') -> All (vn, toPNFFormula (Imp (f1', f2')))
                | _ -> f
        | All (vn, f1) -> All (vn, toPNFFormula f1)
        | Exi (vn, f1) -> Exi (vn, toPNFFormula f1)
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

    let rec toPNFProof (newAssumptionName, newVariableName) f_cur f_goal proof =
        let fromPNFProof = fromPNFProof (newAssumptionName, newVariableName)
        let toPNFProof = toPNFProof (newAssumptionName, newVariableName)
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
                toPNFProof (Exi (v_name, Neg f1')) f_goal reformed_proof
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                negExi f_cur (newAssumptionName ()) new_var_name proof
                |> toPNFProof (All (v_name, Neg f1')) f_goal
            | _ -> 
                let f1' = toPNFFormula f1
                let assump_n1 = newAssumptionName ()
                let negI_proof1 = NegE (fromPNFProof f1' f1 (Assumption assump_n1), proof)
                NegI ((assump_n1, f1'), negI_proof1)
                |> toPNFProof (Neg f1') f_goal
        | Con (f1, f2), _ ->
            match f1 with
            | All (v_name, f1') ->
                let new_var_name = newVariableName ()
                conAllLeft f_cur new_var_name proof
                |> toPNFProof (All (v_name, Con (f1', f2))) f_goal
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                conExiLeft f_cur (newAssumptionName ()) new_var_name proof
                |> toPNFProof (Exi (v_name, Con (f1', f2))) f_goal
            | _->   
                match f2 with
                | All (v_name, f2') ->
                    let new_var_name = newVariableName ()
                    conAllRight f_cur new_var_name proof
                    |> toPNFProof (All (v_name, Con (f1, f2'))) f_goal
                | Exi (v_name, f2') -> 
                    let new_var_name = newVariableName ()
                    conExiRight f_cur (newAssumptionName ()) new_var_name proof
                    |> toPNFProof (Exi (v_name, Con (f1, f2'))) f_goal
                | _->  
                    let p1 = ConE1 proof
                    let p2 = ConE2 proof
                    let f1_goal = toPNFFormula f1
                    let f2_goal = toPNFFormula f2
                    ConI(toPNFProof f1 f1_goal p1, toPNFProof f2 f2_goal p2)
                    |> toPNFProof (Con (f1_goal, f2_goal)) f_goal
        | Dis (f1, f2), _ ->
            match f1 with
            | All (v_name, f1') ->
                let new_var_name = newVariableName ()
                disAllLeft f_cur (newAssumptionName (), newAssumptionName ()) new_var_name proof
                |> toPNFProof (All (v_name, Dis (f1', f2))) f_goal
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                disExiLeft f_cur (newAssumptionName (), newAssumptionName (), newAssumptionName ()) new_var_name proof
                |> toPNFProof (Exi (v_name, Dis (f1', f2))) f_goal
            | _-> 
                match f2 with
                | All (v_name, f2') ->
                    let new_var_name = newVariableName ()
                    disAllRight f_cur (newAssumptionName (), newAssumptionName ()) new_var_name proof
                    |> toPNFProof (All (v_name, Dis (f1, f2'))) f_goal
                | Exi (v_name, f2') -> 
                    let new_var_name = newVariableName ()
                    disExiRight f_cur (newAssumptionName (), newAssumptionName (), newAssumptionName ()) new_var_name proof
                    |> toPNFProof (Exi (v_name, Dis (f1, f2'))) f_goal
                | _-> 
                    let f1' = toPNFFormula f1
                    let f2' = toPNFFormula f2
                    let DisE_assump1 = newAssumptionName ()
                    let DisE_assump2 = newAssumptionName ()
                    let disE_proof1 = DisI1 (toPNFProof f1 f1' (Assumption DisE_assump1), f2')
                    let disE_proof2 = DisI2 (f1', toPNFProof f2 f2' (Assumption DisE_assump2))
                    DisE (proof, (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
                    |> toPNFProof (Dis (f1', f2')) f_goal
        | Imp (f1, f2), _ ->
            match f1 with
            | All (v_name, f1') -> 
                let new_var_name1 = newVariableName ()
                let new_var_name2 = newVariableName ()
                let assumptions = List.init 10 (fun i -> newAssumptionName ())
                impAllLeft f_cur assumptions new_var_name1 new_var_name2 proof
                |> toPNFProof (Exi (v_name, Imp (f1', f2))) f_goal
            | Exi (v_name, f1') -> 
                let new_var_name = newVariableName ()
                impExiLeft f_cur (newAssumptionName ()) new_var_name proof
                |> toPNFProof (All (v_name, Imp (f1', f2))) f_goal
            | _->  
                match f2 with
                | All (v_name, f2') -> 
                    let new_var_name = newVariableName ()
                    impAllRight f_cur (newAssumptionName ()) new_var_name proof
                    |> toPNFProof (All (v_name, Imp (f1, f2'))) f_goal
                | Exi (v_name, f2') ->
                    let new_var_name1 = newVariableName ()
                    let new_var_name2 = newVariableName ()
                    let assumptions = List.init 11 (fun i -> newAssumptionName ())
                    impExiRight f_cur assumptions new_var_name1 new_var_name2 proof
                    |> toPNFProof (Exi (v_name, Imp (f1, f2'))) f_goal
                | _-> 
                    let f1' = toPNFFormula f1
                    let f2' = toPNFFormula f2
                    let ImpI_assump1 = newAssumptionName ()
                    let rec_proof1 = fromPNFProof f1' f1 (Assumption ImpI_assump1)
                    let rec_proof2 = toPNFProof f2 f2' (ImpE (proof, rec_proof1))
                    ImpI((ImpI_assump1, f1'), rec_proof2)
                    |> toPNFProof (Imp (f1', f2')) f_goal
        | All (v_name, f1), All (_, f1') -> 
            let new_var_name = newVariableName ()
            let f1_sub = substitute (Var new_var_name) v_name f1
            let f1'_sub = substitute (Var new_var_name) v_name f1'
            let alli_proof = toPNFProof f1_sub f1'_sub (AllE(proof, Var new_var_name))
            AllI((new_var_name, alli_proof), v_name)
        | Exi (v_name, f1), Exi (_, f1') -> 

            let ExiE_assump = newAssumptionName ()
            let new_var_name = newVariableName ()
            let f1_sub = substitute (Var new_var_name) v_name f1
            let f1'_sub = substitute (Var new_var_name) v_name f1'
            let rec_proof = toPNFProof f1_sub f1'_sub (Assumption ExiE_assump)
            let exiE_proof = ExiI (f1', rec_proof, Var new_var_name, v_name)
            ExiE (ExiE_assump, proof, (new_var_name, exiE_proof))
        | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

    and fromPNFProof (newAssumptionName, newVariableName) f_cur f_goal proof =
        let fromPNFProof = fromPNFProof (newAssumptionName, newVariableName)
        let toPNFProof = toPNFProof (newAssumptionName, newVariableName)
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

                let f1''pnf = toPNFFormula f1''
                let l2 = toPNFProof f1'' f1''pnf (Assumption NegI_assump)
                let sub_cur = 
                    match f1''pnf with
                    | Exi (_, f1''') -> substitute (Var v_name') v_name f1'''
                    | _ -> failwith "fail"
                let sub_goal = substitute (Var v_name') v_name f1'
                let l3 = fromPNFProof sub_cur sub_goal (Assumption ExiE_assump)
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
                    let l6 = fromPNFProof f' f1'' (AllI ((v_name', l5), v_name))
                    ConI (l6, l3)
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = AllE (l1, Var v_name)
                    let l3 = ConE1 l2
                    let l4 = AllE (l1, Var v_name')
                    let l5 = ConE2 l4
                    let f' = All (v_name, f2')
                    let l6 = fromPNFProof f' f2'' (AllI ((v_name', l5), v_name))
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
                    let l12 = fromPNFProof (All (v_name, f1')) f1'' (AllI ((v_name', l11), v_name))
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
                    let l12 = fromPNFProof (All (v_name, f2')) f2'' (AllI ((v_name', l11), v_name))
                    let l13 = DisI2 (f1'', l12)
                    DisE (l2, (DisE1_assump, l4), (DisE2_assump, l13))
                else failwith "All cannot be moved in but f_cur not equal f_goal"
            | Imp (f1', f2'), Imp (f1'', f2'') ->
                //find ud af hvor den skal rykkes ind. Ryk den ind og kald rekursivt.
                let ExiE_assump = newAssumptionName ()
                let ImpI_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let f1''pnf = toPNFFormula f1''
                    let l2 = toPNFProof f1'' f1''pnf (Assumption ImpI_assump)

                    let sub_cur = 
                        match f1''pnf with
                        | Exi (_, f1''') -> substitute (Var v_name') v_name f1'''
                        | _ -> failwith "fail"
                    let sub_goal = substitute (Var v_name') v_name f1'

                    let l3 = fromPNFProof sub_cur sub_goal (Assumption ExiE_assump)
                    let l4 = AllE (l1, Var v_name')
                    let l5 = ImpE (l4, l3)
                    let l6 = ExiE (ExiE_assump, l2, (v_name', l5))
                    ImpI ((ImpI_assump, f1''), l6)
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ImpI_assump
                    let l3 = AllE (l1, Var v_name')
                    let l4 = ImpE (l3, l2)
                    let l5 = fromPNFProof (All (v_name, f2')) f2'' (AllI ((v_name', l4), v_name))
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
                let l3 = fromPNFProof f1_sub f1''_sub l2
                fromPNFProof (All (v_name, f1'')) f_goal (AllI ((v_name'', l3), v_name))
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
                let f1''pnf = toPNFFormula f1''
                let l2 = toPNFProof f1'' f1''pnf (Assumption NegI_assump)

                let sub_cur = 
                    match f1''pnf with
                    | All (_, f1''') -> substitute (Var v_name') v_name f1'''
                    | _ -> failwith "fail"
                let sub_goal = substitute (Var v_name') v_name f1'

                let l3 = Assumption ExiE_assump
                let l4 = fromPNFProof sub_cur sub_goal (AllE (l2, Var v_name'))
                let l5 = NegE (l4, l3)
                let l6 = ExiE (ExiE_assump, l1, (v_name', l5))
                NegI ((NegI_assump, f1''), l6)
            | Con (f1', f2'), Con (f1'', f2'') ->
                let ExiE_assump = newAssumptionName ()
                if isVarIntroduced v_name f1'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let l3 = ConE1 l2
                    let l4 = fromPNFProof (Exi(v_name, f1')) f1'' (ExiI (f1', l3, Var v_name', v_name))
                    let l5 = ConE2 l2
                    let l6 = ConI (l4, l5)
                    ExiE (ExiE_assump, l1, (v_name', l6))
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ExiE_assump
                    let l3 = ConE2 l2
                    let l4 = fromPNFProof (Exi(v_name, f2')) f2'' (ExiI (f2', l3, Var v_name', v_name))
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
                    let l4 = fromPNFProof (Exi(v_name, f1')) f1'' (ExiI (f1', l3, Var v_name', v_name))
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
                    let l6 = fromPNFProof (Exi(v_name, f2')) f2''  (ExiI (f2', l5, Var v_name', v_name))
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
                    let f1''pnf = toPNFFormula f1''

                    let sub_cur = 
                        match f1''pnf with
                        | All (_, f1''') -> substitute (Var v_name') v_name f1'''
                        | _ -> failwith "fail"
                    let sub_goal = substitute (Var v_name') v_name f1'

                    let l3 = toPNFProof f1'' f1''pnf (Assumption ImpI_assump) 
                    let l4 = fromPNFProof sub_cur sub_goal (AllE (l3, Var v_name'))
                    let l5 = ImpE (l2, l4)
                    let l6 = ImpI ((ImpI_assump, f1''), l5)
                    ExiE (ExiE_assump, l1, (v_name', l6))
                elif isVarIntroduced v_name f2'' then
                    let l1 = proof
                    let l2 = Assumption ImpI_assump
                    let l3 = Assumption ExiE_assump
                    let l4 = ImpE (l3, l2)
                    let l5 = ExiI (f2', l4, Var v_name', v_name)
                    let l6 = fromPNFProof (Exi(v_name, f2')) f2'' (ExiE (ExiE_assump, l1, (v_name', l5)))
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
                let l3 = fromPNFProof f1_sub f1''_sub l2
                let l4 = ExiI (f1'', l3, Var v_name'', v_name)
                fromPNFProof (Exi (v_name, f1'')) f_goal (ExiE (ExiE_assump, l1, (v_name'', l4)))
            | _ -> failwithf "No pattern matched when meeting Exi and cur != goal: %s != %s" (ppFormula f_cur) (ppFormula f_goal)
        | _ -> failwithf "Nothing to move in??? from %s to %s" (ppFormula f_cur) (ppFormula f_goal)

    let f_renamed, toRenamed, fromRenamed = toRenamedQuantifiers f
    let f_PNF = toPNFFormula f_renamed
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_PNF", makeVariableCreatorFun f proof "x_PNF"

    let toPNFProof proof =
         let f_renamed_proof = toRenamed proof
         toPNFProof (name_funs f_renamed_proof) f_renamed f_PNF f_renamed_proof
    let fromPNFProof proof =
        let f_renamed_proof = fromPNFProof (name_funs proof) f_PNF f_renamed proof
        fromRenamed f_renamed_proof
    f_PNF, toPNFProof, fromPNFProof

// let pnfEquvilenceProof f_non_pnf normalize_bool : (ProofSchema * ProofSchema) =
//     let pred_fun_arities = extractPredFunArities f_non_pnf
//     let proof_to_renaming : ProofSchema = 
//         let (p, f_pnf)  = toPnfProof f_non_pnf (Assumption "Premise")
//         let antecedents_to = Map.ofList ["Premise", f_non_pnf]
//         let ps = (pred_fun_arities, antecedents_to, f_pnf, p)
//         if normalize_bool then (pred_fun_arities, antecedents_to, f_pnf, normalizeProof ps)
//         else ps

//     let proof_from_renaming : ProofSchema = 
//         let (p, f_pnf) = fromPnfProof f_non_pnf (Assumption "Premise")
//         let antecedents_from = Map.ofList ["Premise", f_pnf]
//         let ps = (pred_fun_arities, antecedents_from, f_non_pnf, p)
//         if normalize_bool then (pred_fun_arities, antecedents_from, f_non_pnf, normalizeProof ps)
//         else ps
//     (proof_to_renaming, proof_from_renaming)

let toPCNF f : Formula * (Proof -> Proof) * (Proof -> Proof) =
    let rec toPCNFFormula f = 
        match f with
        | Exi (vn, f1) -> Exi (vn, toPCNFFormula f1)
        | All (vn, f1) -> All (vn, toPCNFFormula f1)
        | _            -> 
            let f_cnf, _, _ = toCNF f
            f_cnf

    let rec toPCNFProof (newAssumptionName, newVariableName) f_cur f_goal proof =
        let toPCNFProof = toPCNFProof (newAssumptionName, newVariableName)
        match f_cur, f_goal with
        | All (v_name, f1),   All (v_name', f1') -> 
            let v_name' = newVariableName () 
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            AllI((v_name', toPCNFProof f1_sub f1'_sub (AllE(proof, Var v_name'))), v_name)
        | Exi (v_name, f1), Exi (v_name', f1') ->
            let v_name' =  newVariableName ()
            let ExiE_assump = newAssumptionName ()
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            let l1 = ExiI (f1', toPCNFProof f1_sub f1'_sub (Assumption ExiE_assump), Var v_name', v_name)
            ExiE (ExiE_assump, proof, (v_name', l1))
        | _ -> 
            // let impl_free_formula = toIFF f_cur
            // let nnf_formula = toNNF impl_free_formula
            // let toImplFreeProof = toImplFreeProof f_cur impl_free_formula proof
            // let toNNFProof = toNNFProof impl_free_formula nnf_formula toImplFreeProof
            // toCNFProof nnf_formula f_goal toNNFProof
            
            let f_cnf, toCNFProof, _ = toCNF f_cur
            if f_goal <> f_cnf then failwith "CNF problem"
            toCNFProof proof
        
    let rec fromPCNFProof (newAssumptionName, newVariableName) f_cur f_goal proof =
        let fromPCNFProof = fromPCNFProof (newAssumptionName, newVariableName)
        match f_cur, f_goal with
        | All (v_name, f1),   All (v_name', f1') -> 
            let v_name' = newVariableName () 
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            AllI((v_name', fromPCNFProof f1_sub f1'_sub (AllE(proof, Var v_name'))), v_name)
        | Exi (v_name, f1), Exi (v_name', f1') -> 
            let v_name' =  newVariableName ()
            let ExiE_assump = newAssumptionName ()
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            let l1 = ExiI (f1', fromPCNFProof f1_sub f1'_sub (Assumption ExiE_assump), Var v_name', v_name)
            ExiE (ExiE_assump, proof, (v_name', l1))
        | _ ->
            let f_cnf, _, fromCNFProof = toCNF f_goal
            if f_cur <> f_cnf then failwith "CNF problem"
            // let nnf_formula = toNNF impl_free_formula
            // let fromCNFProof = fromCNFProof f_cur nnf_formula proof
            // let fromNNFProof = fromNNFProof nnf_formula impl_free_formula fromCNFProof
            // fromImplFreeProof impl_free_formula f_goal fromNNFProof
            fromCNFProof proof

    let f_PNF, toPNF, fromPNF = toPNF f
    let f_PCNF = toPCNFFormula f_PNF
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_PCNF", makeVariableCreatorFun f proof "x_PCNF"

    let toPNFProof proof =
         let f_PNF_proof = toPNF proof
         toPCNFProof (name_funs f_PNF_proof) f_PNF f_PCNF f_PNF_proof
    let fromPNFProof proof =
        let f_PNF_proof = fromPCNFProof (name_funs proof) f_PCNF f_PNF proof
        fromPNF f_PNF_proof
    f_PCNF, toPNFProof, fromPNFProof

let pcnfEquvilenceProof f normalize_bool : (ProofSchema * ProofSchema) =
    let pred_fun_arities = extractPredFunArities f

    let f_PCNF, toPCNF, fromPCNF = toPCNF f
     
    let proof_to_pcnf_schema = 
        let antecedents_to_pcnf = Map.ofList ["Premise", f]
        let ps = (pred_fun_arities, antecedents_to_pcnf, f_PCNF, toPCNF (Assumption "Premise"))
        if normalize_bool then (pred_fun_arities, antecedents_to_pcnf, f_PCNF, normalizeProof ps)
        else ps

    let proof_from_pcnf_schema = 
        let antecedents_from_pcnf = Map.ofList ["Premise", f_PCNF]
        let ps = (pred_fun_arities, antecedents_from_pcnf, f, fromPCNF (Assumption "Premise"))
        if normalize_bool then (pred_fun_arities, antecedents_from_pcnf, f, normalizeProof ps)
        else ps

    (proof_to_pcnf_schema, proof_from_pcnf_schema)
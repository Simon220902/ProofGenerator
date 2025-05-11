module PNF

open ProofSyntax
open OccursFreeIn
open Substitute
open CNF
let exi (vn, f) = Exi (vn, f)
let all (vn, f) = All (vn, f)
let neg f = Neg f
let con (f1, f2) = Con (f1, f2)
let dis (f1, f2) = Dis (f1, f2)
let imp (f1, f2) = Imp (f1, f2)

let rec pickNewName taken name =
    if Set.contains name taken then pickNewName taken (name + "'")
    else name

let rec helperFun1 f vn quan wrap v_names =
    if Set.contains vn v_names then
        let free_vars = freeVars f
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f' = substitute (Var new_name) vn f
        quan (new_name, toPNF v_names' (wrap f'))
    else
        quan (vn, toPNF v_names (wrap f))

and helperFun2 f1 f2 vn quan wrap v_names =
    if Set.contains vn v_names || occursFreeIn vn f2 then
        let free_vars = Set.union (freeVars f1) (freeVars f2)
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f1' = substitute (Var new_name) vn f1
        quan (new_name, toPNF v_names' (wrap (f1', f2)))
    else
        quan (vn, toPNF v_names (wrap (f1,f2)))

and helperFun3 f1 f2 vn quan wrap v_names =
    if Set.contains vn v_names || occursFreeIn vn f1 then
        let free_vars = Set.union (freeVars f1) (freeVars f2)
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f2' = substitute (Var new_name) vn f2
        quan (new_name, toPNF v_names' (wrap (f1, f2')))
    else
        quan (vn, toPNF v_names (wrap (f1,f2)))

and toPNF v_names f =
    let toPF1 = toPNF v_names
    match f with
    | Neg f1 -> 
        match toPF1 f1 with
        | Exi (vn, f1') -> helperFun1 f1' vn all neg v_names
        | All (vn, f1') -> helperFun1 f1' vn exi neg v_names
        | _ -> f
    | Con (f1, f2) -> // We assume the universe is not empty (and therefore disregard the mild condition)
        match toPF1 f1, toPF1 f2 with
        | Exi (vn, f1'), f2' -> helperFun2 f1' f2' vn exi con v_names
        | All (vn, f1'), f2' -> helperFun2 f1' f2' vn all con v_names
        | f1', Exi (vn, f2') -> helperFun3 f1' f2' vn exi con v_names
        | f1', All (vn, f2') -> helperFun3 f1' f2' vn all con v_names
        | _ -> f
    | Dis (f1, f2) ->
        match toPF1 f1, toPF1 f2 with
        | Exi (vn, f1'), f2' -> helperFun2 f1' f2' vn exi dis v_names
        | f1', Exi (vn, f2') -> helperFun3 f1' f2' vn exi dis v_names
        | All (vn, f1'), f2' -> helperFun2 f1' f2' vn all dis v_names
        | f1', All (vn, f2') -> helperFun3 f1' f2' vn all dis v_names
        | _ -> f
    | Imp (f1, f2) ->
        match toPF1 f1, toPF1 f2 with
        | Exi (vn, f1'), f2' -> helperFun2 f1' f2' vn all imp v_names
        | All (vn, f1'), f2' -> helperFun2 f1' f2' vn exi imp v_names
        | f1', Exi (vn, f2') -> helperFun3 f1' f2' vn exi imp v_names
        | f1', All (vn, f2') -> helperFun3 f1' f2' vn all imp v_names
        | _ -> f
    | All (vn, f1) -> All (vn, toPF1 f1)
    | Exi (vn, f1) -> Exi (vn, toPF1 f1)
    | Top | Bot | Pred _ | Eq _ -> f

let pickFreshVariableName proof name =
    let rec extractVariablesTerm (term : Term) = 
        match term with
        | Var x -> Set.singleton x
        | Fun (fn, terms) -> List.map extractVariablesTerm terms |> Set.unionMany
    let rec extractTakenNames f =
        match f with
        | Top | Bot ->  Set.empty
        | Pred (_, terms) -> Set.unionMany (List.map extractVariablesTerm terms)
        | Eq (t1, t2) -> Set.union (extractVariablesTerm t2) (extractVariablesTerm t1)
        | Neg f1 -> extractTakenNames f1
        | Con (f1, f2) 
        | Dis (f1, f2) 
        | Imp (f1, f2) -> Set.union (extractTakenNames f1) (extractTakenNames f2)
        | All (v_name, f1)
        | Exi (v_name, f1) -> Set.add v_name (extractTakenNames f1)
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
        | ExiE (_, p1, (vn, p2)) -> Set.empty
        | ExiI (_, p1, t, vn) -> Set.empty
        | AllE  (p1, t) ->  Set.empty
        | AllI  ((vn1, p), vn2) ->Set.empty
        | EqI   t ->                   Set.empty             
        | EqE   ((_, vn), p1, p2) -> Set.empty
    let taken = extractTakenNames proof
    pickNewName taken name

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

let rec renameQuantifiersEqProof proof f_cur f_goal =
    match f_cur, f_goal with
    | _ when f_cur = f_goal -> proof
    | Top, Top -> proof
    | Bot, Top -> proof
    | Pred _, Pred _ -> proof
    | Neg f1, Neg f1' -> 
        let DisE_assump1 = pickFreeAssumptionName [proof] "DisE_assump1"
        let DisE_assump2 = pickFreeAssumptionName [proof] "DisE_assump2"
        let disE_proof1 = 
            let bot_proof = NegE (renameQuantifiersEqProof (Assumption DisE_assump1) f1' f1, proof)
            BotE (bot_proof, Neg f1')
        let disE_proof2 = Assumption DisE_assump2
        DisE (LEM f1', (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
    | Con (f1, f2), Con (f1', f2') ->
        ConI (renameQuantifiersEqProof (ConE1 proof) f1 f1', renameQuantifiersEqProof (ConE2 proof) f2 f2')
    | Dis (f1, f2), Dis (f1', f2') ->
        let DisE_assump1 = pickFreeAssumptionName [proof] "DisE_assump1"
        let DisE_assump2 = pickFreeAssumptionName [proof] "DisE_assump2"
        let disE_proof1 = DisI1(renameQuantifiersEqProof (Assumption DisE_assump1) f1 f1', f2')
        let disE_proof2 = DisI2(f1', renameQuantifiersEqProof (Assumption DisE_assump2) f2 f2')
        DisE (proof, (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
    | Imp (f1, f2), Imp (f1', f2') ->
        let ImpI_assump = pickFreeAssumptionName [proof] "ImpI_assump"
        ImpI((ImpI_assump, f1'), renameQuantifiersEqProof (ImpE (proof, renameQuantifiersEqProof (Assumption ImpI_assump) f1' f1)) f2 f2')
    | All (v_name, f1), All (v_name', f1') ->
        AllI((v_name, renameQuantifiersEqProof (AllE(proof, Var v_name)) f1 f1'), v_name')
    | Exi (v_name, f1), Exi (v_name', f1') ->
        let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
        ExiE (ExiE_assump, proof, (v_name', ExiI (f1', renameQuantifiersEqProof (Assumption ExiE_assump) f1 f1', Var v_name', v_name')))
    | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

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

let rec toPnfEqProof proof f_cur f_goal = 
    match f_cur, f_goal with
    | _ when f_cur = f_goal -> proof
    | Eq _, Eq _
    | Pred _, Pred _ -> proof
    | Neg f1,  _ ->
        let f1' = toPNF Set.empty f1
        let DisE_assump1 = pickFreeAssumptionName [proof] "DisE_assump1"
        let DisE_assump2 = pickFreeAssumptionName [proof] "DisE_assump2" 
        let disE_proof1 = NegE (fromPnfEqProof (Assumption DisE_assump1) f1' f1, proof)
        let disE_proof2 = Assumption DisE_assump2
        let rec_proof = DisE (LEM f1', (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
        match f1' with
        | All (v_name, f1'') -> 
            let box1_assump = pickFreeAssumptionName [proof] "box1"
            let l1 = rec_proof
            let l2 = Assumption box1_assump
            let l3 = l2
            let l4 = AllI ((v_name, l3), v_name)
            let l5 = NegE (l4, l1)
            let f' = (toPNF Set.empty (Neg f1''))
            let l6 = toPnfEqProof (NegI ((box1_assump, f1''), l5)) (Neg f1'') f'
            ExiI (f', l6, Var v_name, v_name)
        | Exi (v_name, f1'') -> 
            let box1_assump = pickFreeAssumptionName [proof] "box1"
            let l1 = rec_proof
            let l2 = Assumption box1_assump
            let l3 = ExiI (f1'', l2, Var v_name, v_name)
            let l4 = NegE (l3, l1)
            let l5 = toPnfEqProof (NegI ((box1_assump, f1''), l4)) (Neg f1'') (toPNF Set.empty (Neg f1''))
            AllI ((v_name, l5), v_name)
        | _ -> failwith "nothing to do???"
    | Con (f1, f2), _ ->
        let f1' = (toPNF Set.empty f1)
        match f1' with
        | All (v_name, f1'') ->
            let l1 = proof
            let l2 = toPnfEqProof (ConE1 l1) f1 f1'
            let l3 = ConE2 l1
            let l4 = AllE (l2, Var v_name)
            let l5 = toPnfEqProof (ConI (l4, l3)) (Con (f1'', f2)) (toPNF Set.empty (Con (f1'', f2)))
            AllI ((v_name, l5), v_name)
        | Exi (v_name, f1'') -> 
            let box1_assump = pickFreeAssumptionName [proof] "box1"
            let l1 = proof
            let l2 = toPnfEqProof (ConE1 l1) f1 f1'
            let l3 = ConE2 l1
            let l4 = Assumption box1_assump
            let f' = toPNF Set.empty (Con (f1'', f2))
            let l5 = toPnfEqProof (ConI (l4, l3)) (Con (f1'', f2)) f'
            let l6 = ExiI (f', l5, Var v_name, v_name)
            ExiE (box1_assump, l2, (v_name, l6))
        | _->   
            let f2' = (toPNF Set.empty f2)
            match f2' with
            | All (v_name, f2'') ->
                let l1 = proof
                let l2 = ConE1 l1
                let l3 = toPnfEqProof (ConE2 l1) f2 f2'
                let l4 = AllE (l3, Var v_name)
                let l5 = toPnfEqProof (ConI (l2, l4)) (Con (f1, f2'')) (toPNF Set.empty (Con (f1, f2'')))
                AllI ((v_name, l5), v_name)
            | Exi (v_name, f2'') -> 
                let box1_assump = pickFreeAssumptionName [proof] "box1"
                let l1 = proof
                let l2 = ConE1 l1
                let l3 = toPnfEqProof (ConE2 l1) f2 f2'
                let l4 = Assumption box1_assump
                let f' = toPNF Set.empty (Con (f1, f2''))
                let l5 = toPnfEqProof (ConI (l2, l4)) (Con (f1, f2'')) f'
                let l6 = ExiI (f', l5, Var v_name, v_name)
                ExiE (box1_assump, l3, (v_name, l6))
            | _-> failwith "nothing to do???"
    | Dis (f1, f2), _ ->
        let f1' = (toPNF Set.empty f1)
        let box1_assump = pickFreeAssumptionName [proof] "box1"
        let box2_assump = pickFreeAssumptionName [proof] "box2"
        let box3_assump = pickFreeAssumptionName [proof] "box3"
        match f1' with
        | All (v_name, f1'') ->
            let l1 = proof
            let l2 = Assumption box1_assump
            let l3 = AllE (l2, Var v_name)
            let f' = toPNF Set.empty (Dis (f1'', f2))
            let l4 = toPnfEqProof (DisI1 (l3, f2)) (Dis (f1'', f2)) f'
            let l5 = AllI ((v_name, l4), v_name)
            let l6 = Assumption box2_assump
            let l7 = toPnfEqProof (DisI2(f1'', l6)) (Dis (f1'', f2)) f'
            let l8 = AllI ((v_name, l7), v_name)
            DisE(l1, (box1_assump, l5), (box2_assump, l8))
        | Exi (v_name, f1'') -> 
            let l1 = proof
            let l2 = Assumption box1_assump
            let l3 = Assumption box2_assump
            let f' = toPNF Set.empty (Dis (f1'', f2))
            let l4 = toPnfEqProof (DisI1(l3, f2)) (Dis (f1'', f2)) f'
            let l5 = ExiI (f', l4, Var v_name, v_name)
            let l6 = ExiE (box2_assump, l2, (v_name, l5))
            let l7 = Assumption box3_assump
            let l8 = toPnfEqProof (DisI2 (f1'', l7)) (Dis (f1'', f2)) f'
            let l9 = ExiI (f', l8, Var v_name, v_name)
            DisE(l1, (box1_assump, l6), (box3_assump, l9))
        | _->
            let f2' = (toPNF Set.empty f2)
            match f2' with
            | All (v_name, f2'') ->
                let l1 = proof
                let l2 = Assumption box2_assump
                let f' = toPNF Set.empty (Dis (f1, f2''))
                let l3 = toPnfEqProof (DisI1(l2, f2'')) (Dis (f1, f2'')) f'
                let l4 = AllI ((v_name, l3), v_name)
                let l5 = Assumption box1_assump
                let l6 = AllE (l5, Var v_name)
                let l7 = toPnfEqProof (DisI2 (f1, l6)) (Dis (f1, f2'')) f'
                let l8 = AllI ((v_name, l7), v_name)
                DisE(l1, (box1_assump, l4), (box2_assump, l8))
            | Exi (v_name, f2'') -> 
                let l1 = proof
                let l2 = Assumption box1_assump
                let f' = toPNF Set.empty (Dis (f1, f2''))
                let l3 = toPnfEqProof (DisI1 (l2, f2'')) (Dis (f1, f2'')) f'
                let l4 = ExiI (f', l3, Var v_name, v_name)
                let l5 = Assumption box2_assump
                let l6 = Assumption box3_assump
                let l7 = toPnfEqProof (DisI2(f1, l6)) (Dis (f1, f2'')) f'
                let l8 = ExiI (f', l7, Var v_name, v_name)
                let l9 = ExiE (box2_assump, l5, (v_name, l8))
                DisE(l1, (box1_assump, l4), (box3_assump, l9))
            | _-> failwith "nothing to do???"
    | Imp (f1, f2), _ ->
        // ImpI((ImpI_assump, f1'), toPnfEqProof (ImpE (proof, fromPnfEqProof (Assumption ImpI_assump) f1' f1)) f2 f2')
        let f1' = (toPNF Set.empty f1)
        match f1' with
        | All (v_name, f1'') -> 
            let ImpI_assump1 = pickFreeAssumptionName [proof] "ImpI_assump1"
            let ImpI_assump2 = pickFreeAssumptionName [proof] "ImpI_assump2"
            let l1 = ImpI((ImpI_assump1, f1'),  ImpE (proof, fromPnfEqProof (Assumption ImpI_assump1) f1' f1))
            let l2 = Assumption ImpI_assump2
            let l3 = l2
            let l4 = AllI ((v_name, l3), v_name)
            let l5 = ImpE (l1, l4)
            let f' = toPNF Set.empty (Imp (f1'', f2))
            let l6 = toPnfEqProof (ImpI ((ImpI_assump2, f1''), l5)) (Imp (f1'', f2)) f'
            ExiI (f', l6, Var v_name, v_name)
        | Exi (v_name, f1'') -> 
            let ImpI_assump1 = pickFreeAssumptionName [proof] "ImpI_assump1"
            let ImpI_assump2 = pickFreeAssumptionName [proof] "ImpI_assump2"
            let l1 = ImpI((ImpI_assump1, f1'),  ImpE (proof, fromPnfEqProof (Assumption ImpI_assump1) f1' f1))
            let l2 = Assumption ImpI_assump2
            let l3 = ExiI (f1'', l2, Var v_name, v_name)
            let l4 = toPnfEqProof (ImpI ((ImpI_assump2, f1''), ImpE (l1, l3))) (Imp (f1'', f2)) (toPNF Set.empty (Imp (f1'', f2)))
            AllI ((v_name, l4), v_name)
        | _->   
            let f2' = (toPNF Set.empty f2)
            match f2' with
            | All (v_name, f2'') -> 
                let ImpI_assump1 = pickFreeAssumptionName [proof] "ImpI_assump1"
                let l1 = proof
                let l2 = Assumption ImpI_assump1
                let l3 = toPnfEqProof (ImpE (l1, l2)) f2 f2'
                let l4 = AllE (l3, Var v_name)
                let l5 = toPnfEqProof (ImpI ((ImpI_assump1, f1), l4)) (Imp(f1, f2'')) (toPNF Set.empty (Imp(f1, f2'')))
                AllI ((v_name, l5), v_name)
            | Exi (v_name, f2'') ->
                let ImpI_assump = pickFreeAssumptionName [proof] "ImpI_assump"
                let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
                let l1 = proof
                let l2 = Assumption ImpI_assump
                let l3 = toPnfEqProof (ImpE (l1, l2)) f2 f2'
                let l4 = Assumption ExiE_assump
                let l5 = ExiE (ExiE_assump, l3, (v_name, l4))
                let f' = toPNF Set.empty (Imp(f1, f2''))
                let l6 = toPnfEqProof (ImpI ((ImpI_assump, f1), l5)) (Imp(f1, f2'')) f'
                ExiI (f', l6, Var v_name, v_name)
            | _-> failwith "nothing to do???"
    | All (v_name, f1), All (v_name', f1') ->
        AllI((v_name, toPnfEqProof (AllE(proof, Var v_name)) f1 f1'), v_name')
    | Exi (v_name, f1), Exi (v_name', f1') -> 
        let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
        ExiE (ExiE_assump, proof, (v_name, ExiI (f1', toPnfEqProof (Assumption ExiE_assump) f1 f1', Var v_name', v_name')))
    | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

and fromPnfEqProof proof f_cur f_goal = //proof
    match f_cur with
    | _ when f_cur = f_goal -> proof
    | All (v_name, f1) -> 
        match f1, f_goal with
        | Eq _, Eq _
        | Pred _, Pred _ -> proof
        | Neg f1', Neg f1'' -> 
            let NegI_assump = pickFreeAssumptionName [proof] "NegI_assump"
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            let l1 = proof
            let l2 = toPnfEqProof (Assumption NegI_assump) f1'' (toPNF Set.empty f1'')
            let l3 = Assumption ExiE_assump
            let l4 = AllE (l1, Var v_name)
            let l5 = NegE (l3, l4)
            let l6 = ExiE (ExiE_assump, l2, (v_name, l5))
            NegI ((NegI_assump, f1''), l6)
        | Con (f1', f2'), Con (f1'', f2'') ->   
            if isVarIntroduced v_name f1'' then
                let l1 = proof
                let l2 = AllE (l1, Var v_name)
                let l3 = ConE2 l2
                let l4 = AllE (l1, Var v_name)
                let l5 = ConE1 l4
                let f' = All (v_name, f1')
                let l6 = fromPnfEqProof (AllI ((v_name, l5), v_name)) f' f1''
                ConI (l6, l3)
            elif isVarIntroduced v_name f2'' then
                let l1 = proof
                let l2 = AllE (l1, Var v_name)
                let l3 = ConE1 l2
                let l4 = AllE (l1, Var v_name)
                let l5 = ConE2 l4
                let f' = All (v_name, f2')
                let l6 = fromPnfEqProof (AllI ((v_name, l5), v_name)) f' f2''
                ConI (l3, l6)
            else failwithf "All cannot be moved in but %s and %s differ" (ppFormula f_cur) (ppFormula f_goal)
        | Dis (f1', f2'), Dis (f1'', f2'') ->
            let DisE1_assump = pickFreeAssumptionName [proof] "DisE1_assump"
            let DisE2_assump = pickFreeAssumptionName [proof] "DisE2_assump"
            let DisE3_assump = pickFreeAssumptionName [proof] "DisE1_assump"
            let DisE4_assump = pickFreeAssumptionName [proof] "DisE2_assump"
            if isVarIntroduced v_name f1'' then
                let l1 = proof
                let l2 = LEM f2'
                let l3 = Assumption DisE1_assump
                let l4 = DisI2 (f1'', l3)
                let l5 = Assumption DisE2_assump
                let l6 = AllE (l1, Var v_name)
                let l7 = Assumption DisE3_assump
                let l8 = Assumption DisE4_assump
                let l9 = NegE (l8, l5)
                let l10 = BotE (l9, f1')
                let l11 = DisE (l6, (DisE3_assump, l7), (DisE4_assump, l10))
                let l12 = fromPnfEqProof (AllI ((v_name, l11), v_name)) (All (v_name, f1')) f1''
                let l13 = DisI1 (l12, f2')
                DisE (l2, (DisE1_assump, l4), (DisE2_assump, l13))
            elif isVarIntroduced v_name f2'' then
                let l1 = proof
                let l2 = LEM f1'
                let l3 = Assumption DisE1_assump
                let l4 = DisI1 (l3, f2'')
                let l5 = Assumption DisE2_assump
                let l6 = AllE (l1, Var v_name)
                let l7 = Assumption DisE3_assump
                let l8 = Assumption DisE4_assump
                let l9 = NegE (l8, l5)
                let l10 = BotE (l9, f2')
                let l11 = DisE (l6, (DisE3_assump, l7), (DisE4_assump, l10))
                let l12 = fromPnfEqProof (AllI ((v_name, l11), v_name)) (All (v_name, f2')) f2''
                let l13 = DisI2 (f1', l12)
                DisE (l2, (DisE1_assump, l4), (DisE2_assump, l13))
            else failwith "All cannot be moved in but f_cur not equal f_goal"
        | Imp (f1', f2'), Imp (f1'', f2'') ->
            //find ud af hvor den skal rykkes ind. Ryk den ind og kald rekursivt.
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            let ImpI_assump = pickFreeAssumptionName [proof] "ImpI_assump"
            if isVarIntroduced v_name f1'' then
                let l1 = proof
                let l2 = Assumption ImpI_assump
                let l3 = Assumption ExiE_assump
                let l4 = AllE (l1, Var v_name)
                let l5 = ImpE (l3, l4)
                let l6 = ExiE (ExiE_assump, l2, (v_name, l5))
                ImpI ((ImpI_assump, f1''), l6)
            elif isVarIntroduced v_name f2'' then
                let l1 = proof
                let l2 = Assumption ImpI_assump
                let l3 = AllE (l2, Var v_name)
                let l4 = ImpE (l3, l2)
                let l5 = fromPnfEqProof (AllI ((v_name, l4), v_name)) (All (v_name, f2')) f2''
                ImpI ((ImpI_assump, f1'), l5)
            else failwith "All cannot be moved in but f_cur not equal f_goal"
        | All (v_name', f1'), _ 
        | Exi (v_name', f1'), _ ->
            //recursivt kald x2
            let l1 = proof
            let l2 = AllE (l1, Var v_name)
            let f1'' = removeAllExi v_name f_goal
            let l3 = fromPnfEqProof l2 f1 f1''
            fromPnfEqProof (AllI ((v_name, l3), v_name)) (All (v_name, f1'')) f_goal
        | _ -> failwithf "No pattern matched when meeting All and cur != goal: %s != %s" (ppFormula f_cur) (ppFormula f_goal)
    
    | Exi (v_name, f1) ->
        match f1, f_goal with
        | Eq _, Eq _
        | Pred _, Pred _ -> proof
        | Neg f1', Neg f1'' -> 
            let NegI_assump = pickFreeAssumptionName [proof] "NegI_assump"
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            //ryk den en ind og kald rekursivt 
            let l1 = proof
            let l2 = toPnfEqProof (Assumption NegI_assump) f1'' (All (v_name, f1'))
            let l3 = Assumption ExiE_assump
            let l4 = AllE (l2, Var v_name)
            let l5 = NegE (l4, l3)
            let l6 = ExiE (ExiE_assump, l1, (v_name, l5))
            NegI ((NegI_assump, f1''), l6)
        | Con (f1', f2'), Con (f1'', f2'') ->
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            if isVarIntroduced v_name f1' then
                let l1 = proof
                let l2 = Assumption ExiE_assump
                let l3 = ConE1 l2
                let l4 = fromPnfEqProof (ExiI (Exi(v_name, f1'), l3, Var v_name, v_name)) (Exi(v_name, f1')) f1''
                let l5 = ConE2 l2
                let l6 = ConI (l4, l5)
                ExiE (ExiE_assump, l1, (v_name, l6))
            elif isVarIntroduced v_name f2' then
                let l1 = proof
                let l2 = Assumption ExiE_assump
                let l3 = ConE2 l2
                let l4 = fromPnfEqProof (ExiI (Exi(v_name, f2'), l3, Var v_name, v_name)) (Exi(v_name, f2')) f2''
                let l5 = ConE1 l2
                let l6 = ConI (l5, l4)
                ExiE (ExiE_assump, l1, (v_name, l6))
            else failwith "Exi cannot be moved in but f_cur not equal f_goal"

        | Dis (f1', f2'), Dis (f1'', f2'') ->
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            let DisE1_assump = pickFreeAssumptionName [proof] "DisE_assump"
            let DisE2_assump = pickFreeAssumptionName [proof] "DisE_assump"
            if isVarIntroduced v_name f1' then
                let l1 = proof
                let l2 = Assumption ExiE_assump
                let l3 = Assumption DisE1_assump
                let l4 = fromPnfEqProof (ExiI (Exi(v_name, f1'), l3, Var v_name, v_name)) (Exi(v_name, f1')) f1'' 
                let l5 = DisI1 (l4, f2')
                let l6 = Assumption DisE2_assump
                let l7 = DisI2 (f1'', l6)
                let l8 = DisE (l2, (DisE1_assump, l5), (DisE2_assump, l7))
                ExiE (ExiE_assump, l1, (v_name, l8))
            elif isVarIntroduced v_name f2' then
                let l1 = proof
                let l2 = Assumption ExiE_assump
                let l3 = Assumption DisE1_assump
                let l4 = DisI1 (l3, f2'')
                let l5 = Assumption DisE2_assump
                let l6 = fromPnfEqProof (ExiI (Exi(v_name, f2'), l5, Var v_name, v_name)) (Exi(v_name, f2')) f2'' 
                let l7 = DisI2 (f1', l6)
                let l8 = DisE (l2, (DisE1_assump, l4), (DisE2_assump, l7))
                ExiE (ExiE_assump, l1, (v_name, l8))
            else failwith "Exi cannot be moved in but f_cur not equal f_goal"
        | Imp (f1', f2'), Imp (f1'', f2'') ->
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            let ImpI_assump = pickFreeAssumptionName [proof] "ImpI_assump"
            if isVarIntroduced v_name f1' then
                let l1 = proof
                let l2 = Assumption ExiE_assump
                let l3 = toPnfEqProof (Assumption ImpI_assump) f1'' (All (v_name, f1'))
                let l4 = AllE (l3, Var v_name)
                let l5 = ImpE (l2, l4)
                let l6 = ImpI ((ImpI_assump, f2''), l5)
                ExiE (ExiE_assump, l1, (v_name, l6))
            elif isVarIntroduced v_name f2' then
                let l1 = proof
                let l2 = Assumption ImpI_assump
                let l3 = Assumption ExiE_assump
                let l4 = ImpE (l3, l2)
                let l5 = ExiI (Exi(v_name, f2'), l4, Var v_name, v_name)
                let l6 = fromPnfEqProof (ExiE (ExiE_assump, l1, (v_name, l5))) (Exi(v_name, f2')) f2''
                ImpI ((ImpI_assump, f1'), l6)
            else failwith "Exi cannot be moved in but f_cur not equal f_goal"
        | All (v_name', f1'), _ 
        | Exi (v_name', f1'), _ -> 
            let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
            let l1 = proof
            let f1'' = removeAllExi v_name f_goal
            let l2 = Assumption ExiE_assump
            let l3 = fromPnfEqProof l2 f1 f1''
            let l4 = ExiI (Exi (v_name, f1''), l3, Var v_name, v_name)
            fromPnfEqProof (ExiE (ExiE_assump, l1, (v_name, l4))) (Exi (v_name, f1'')) f_goal
        | _ -> failwithf "No pattern matched when meeting Exi and cur != goal: %s != %s" (ppFormula f_cur) (ppFormula f_goal)
    | _ -> failwith "Nothing to move in???"

let rec toPcnfEqProof proof f_cur f_goal =
    match f_cur, f_goal with
    | All (v_name, f1),   All (v_name', f1') -> 
        let l1 = toPcnfEqProof (AllE (proof, Var v_name)) f1 f1'
        AllI ((v_name, l1), v_name)
    | Exi (v_name, f1), Exi (v_name', f1') -> 
        let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
        let l1 = toPcnfEqProof (Assumption ExiE_assump) f1 f1'
        ExiE (ExiE_assump, proof, (v_name, l1))
    | _ -> 
        let impl_free_formula = implFreeFormula f_cur
        let nnf_formula = NNFFormula impl_free_formula
        let toImplFreeProof = toImplFree f_cur impl_free_formula proof
        let toNNFProof = toNNF impl_free_formula nnf_formula toImplFreeProof
        toCNF nnf_formula f_goal toNNFProof
let rec fromPcnfEqProof proof f_cur f_goal =
    match f_cur, f_goal with
    | All (v_name, f1),   All (v_name', f1') -> 
        let l1 = fromPcnfEqProof (AllE (proof, Var v_name)) f1 f1'
        AllI ((v_name, l1), v_name)
    | Exi (v_name, f1), Exi (v_name', f1') -> 
        let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
        let l1 = fromPcnfEqProof (Assumption ExiE_assump) f1 f1'
        ExiE (ExiE_assump, proof, (v_name, l1))
    | _ ->
        let impl_free_formula = implFreeFormula f_goal
        let nnf_formula = NNFFormula impl_free_formula
        let fromCNFProof = fromCNF f_cur nnf_formula proof
        let fromNNFProof = fromNNF nnf_formula impl_free_formula fromCNFProof
        fromImplFree impl_free_formula f_goal fromNNFProof

module PNF

open ProofSyntax
open OccursFreeIn
open Substitute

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
        quan (new_name, toPF v_names' (wrap f'))
    else
        quan (vn, toPF v_names (wrap f))

and helperFun2 f1 f2 vn quan wrap v_names =
    if Set.contains vn v_names || occursFreeIn vn f2 then
        let free_vars = Set.union (freeVars f1) (freeVars f2)
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f1' = substitute (Var new_name) vn f1
        quan (new_name, toPF v_names' (wrap (f1', f2)))
    else
        quan (vn, toPF v_names (wrap (f1,f2)))

and helperFun3 f1 f2 vn quan wrap v_names =
    if Set.contains vn v_names || occursFreeIn vn f1 then
        let free_vars = Set.union (freeVars f1) (freeVars f2)
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f2' = substitute (Var new_name) vn f2
        quan (new_name, toPF v_names' (wrap (f1, f2')))
    else
        quan (vn, toPF v_names (wrap (f1,f2)))

and toPF v_names f =
    let toPF1 = toPF v_names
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
    | Neg f1, Neg f1' -> 
        let DisE_assump1 = pickFreeAssumptionName [proof] "DisE_assump1"
        let DisE_assump2 = pickFreeAssumptionName [proof] "DisE_assump2"
        let disE_proof1 = NegE (renameQuantifiersEqProof (Assumption DisE_assump1) f1' f1, proof)
        let disE_proof2 = Assumption DisE_assump2
        DisE (LEM f1', (DisE_assump1, disE_proof1), (DisE_assump2, disE_proof2))
    | Con (f1, f2), Con (f1', f2') ->
        ConI (renameQuantifiersEqProof (ConE1 proof) f1 f1', renameQuantifiersEqProof (ConE2 proof) f2 f2')
    | Dis (f1, f2), Dis (f1', f2') ->
        let DisE_assump1 = pickFreeAssumptionName [proof] "DisE_assump1"
        let DisE_assump2 = pickFreeAssumptionName [proof] "DisE_assump2"
        let disE_proof1 = DisI1(renameQuantifiersEqProof (Assumption DisE_assump1) f1 f1', f2')
        let disE_proof2 = DisI2(f1', renameQuantifiersEqProof (Assumption DisE_assump2) f2 f2')
        DisE (proof, (DisE_assump1, disE_proof1), (DisE_assump2, DisI2(f1', disE_proof2)))
    | Imp (f1, f2), Imp (f1', f2') ->
        let ImpI_assump = pickFreeAssumptionName [proof] "ImpI_assump"
        ImpI((ImpI_assump, f1'), renameQuantifiersEqProof (ImpE (proof, renameQuantifiersEqProof (Assumption ImpI_assump) f1' f1)) f2 f2')
    | All (v_name, f1), All (v_name', f1') ->
        AllI((v_name, renameQuantifiersEqProof (AllE(proof, Var v_name)) f1 f1'), v_name')
    | Exi (v_name, f1), Exi (v_name', f1') ->
        let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
        ExiE (ExiE_assump, proof, (v_name, ExiI (f1', renameQuantifiersEqProof (Assumption ExiE_assump) f1 f1', Var v_name', v_name')))
    | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

(* in progress
let rec toPnfEqProof proof f_cur f_goal = 
    match f_cur, f_goal with
    | _ when f_cur = f_goal -> proof
    | Neg f1,  _ ->
        let f1' = toPF Set.empty f1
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
            let l4 = AllI (v_name, (l3, v_name))
            let l5 = NegE (l4, l1)
            let f' = (toPF Set.empty (Neg f1''))
            let l6 = toPnfEqProof (NegI (box1_assump, f1'', l5)) (Neg f1'') f'
            ExiI (f', l6, var v_name, v_name)
        | Exi (v_name, f1'') -> 
            let box1_assump = pickFreeAssumptionName [proof] "box1"
            let l1 = rec_proof
            let l2 = Assumption box1_assump
            let l3 = ExiI (f1'', l2, Var v_name, v_name)
            let l4 = NegE (l3, l1)
            let l5 = toPnfEqProof (NegI (box1_assump, f1'', l4)) (Neg f1'') (toPF Set.empty (Neg f1''))
            AllI (v_name, (l5, v_name))
        | _ -> failwith "nothing to do???"
    | Con (f1, f2), _ ->
        let f1' = (toPF Set.empty f1)
        match f1' with
        | All (v_name, f1'') ->
            let l1 = proof
            let l2 = toPnfEqProof (ConE1 l1) f1 f1'
            let l3 = ConE2 l1
            let l4 = AllE (l2, Var v_name)
            let l5 = toPnfEqProof (ConI (l4, l3)) (Con (f1'', f2)) (toPF Set.empty (Con (f1'', f2)))
            AllI ((v_name, l5), v_name)
        | Exi (v_name, f1'') -> 
            let box1_assump = pickFreeAssumptionName [proof] "box1"
            let l1 = proof
            let l2 = toPnfEqProof (ConE1 l1) f1 f1'
            let l3 = ConE2 l1
            let l4 = Assumption box1_assump
            let f' = toPF Set.empty (Con (f1'', f2))
            let l5 = toPnfEqProof (ConI (l4, l3)) (Con (f1'', f2)) f'
            let l6 = ExiI (f', l5, Var v_name, v_name)
            ExiE (box1_assump, l2, (v_name, l6))
        | _->   
            let f2' = (toPF Set.empty f2)
            match f2' with
            | All (v_name, f2'') ->
                let l1 = proof
                let l2 = ConE1 l1
                let l3 = toPnfEqProof (ConE2 l1) f2 f2'
                let l4 = AllE (l3, Var v_name)
                let l5 = toPnfEqProof (ConI (l2, l4)) (Con (f1, f2'')) (toPF Set.empty (Con (f1, f2'')))
                AllI ((v_name, l5), v_name)
            | Exi (v_name, f2'') -> 
                let box1_assump = pickFreeAssumptionName [proof] "box1"
                let l1 = proof
                let l2 = ConE1 l1
                let l3 = toPnfEqProof (ConE2 l1) f2 f2'
                let l4 = Assumption box1_assump
                let f' = toPF Set.empty (Con (f1, f2''))
                let l5 = toPnfEqProof (ConI (l2, l4)) (Con (f1, f2'')) f'
                let l6 = ExiI (f', l5, Var v_name, v_name)
                ExiE (box1_assump, l2, (v_name, l6))
            | _-> failwith "nothing to do???"
    | Dis (f1, f2), _ ->
        let f1' = (toPF Set.empty f1)
        let box1_assump = pickFreeAssumptionName [proof] "box1"
        let box2_assump = pickFreeAssumptionName [proof] "box2"
        let box3_assump = pickFreeAssumptionName [proof] "box3"
        match f1' with
        | All (v_name, f1'') ->
            let l1 = proof
            let l2 = Assumption box1_assump
            let l3 = AllE (l2, Var v_name)
            let f' = toPF Set.empty (Dis (f1'', f2))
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
            let f' = toPF Set.empty (Dis (f1'', f2))
            let l4 = toPnfEqProof (DisI1(l3, f2)) (Dis (f1'', f2)) f'
            let l5 = ExiI (f', l4, Var v_name, v_name)
            let l6 = ExiE (box2_assump, l2, (v_name, l5))
            let l7 = Assumption box3_assump
            let l8 = toPnfEqProof (DisI2 (f1'', l7)) (Dis (f1'', f2)) f'
            let l9 = ExiI (f', l8, Var v_name, v_name)
            DisE(l1, (box1_assump, l6), (box3_assump, l9))
        | _->
            let f2' = (toPF Set.empty f2)
            match f2' with
            | All (v_name, f2'') ->
                let l1 = proof
                let l2 = Assumption box2_assump
                let f' = toPF Set.empty (Dis (f1, f2''))
                let l3 = toPnfEqProof (DisI1(l2, f2'')) (Dis (f1, f2'')) f'
                let l4 = AllI ((v_name, l3), v_name)
                let l5 = Assumption box1_assump
                let l6 = AllE (l2, Var v_name)
                let l7 = toPnfEqProof (DisI2 (f1, l6)) (Dis (f1, f2'')) f'
                let l8 = AllI ((v_name, l7), v_name)
                DisE(l1, (box1_assump, l5), (box2_assump, l8))
            | Exi (v_name, f2'') -> 
                let l1 = proof
                let l2 = Assumption box1_assump
                let f' = toPF Set.empty (Dis (f1, f2''))
                let l3 = toPnfEqProof (DisI1 (l2, f2'')) (Dis (f1, f2'')) f'
                let l4 = ExiI (f', l3, Var v_name, v_name)
                let l5 = Assumption box2_assump
                let l6 = Assumption box3_assump
                let l7 = toPnfEqProof (DisI2(f1, l6)) (Dis (f1, f2'')) f'
                let l8 = ExiI (f', l7, Var v_name, v_name)
                let l9 = ExiE (box2_assump, l5, (v_name, l8))
                DisE(l1, (box1_assump, l6), (box3_assump, l9))
            | _-> failwith "nothing to do???"
    | Imp (f1, f2), _ ->
        let ImpI_assump = pickFreeAssumptionName [proof] "ImpI_assump"
        // ImpI((ImpI_assump, f1'), toPnfEqProof (ImpE (proof, fromPnfEqProof (Assumption ImpI_assump) f1' f1)) f2 f2')
        let f1' = (toPF Set.empty f1)
        match f1' with
        | All (v_name, f1'') ->
           
        | Exi (v_name, f1'') -> 
            let l1 = proof
            let l2 = fromPnfEqProof (Assumption ImpI_assump) f1' f1
            let l3 = ExiI (f1, l2, Var v_name, v_name)
            let l4 = ImpE (l3, l1)
            let l5 = ImpI (ImpI_assump, f'')
        | _->   
            let f2' = (toPF Set.empty f2)
            match f2' with
            | All (v_name, f2'') ->
               
            | Exi (v_name, f2'') -> 
                
            | _-> failwith "nothing to do???"
    | All (v_name, f1), All (v_name', f1') ->
        AllI((v_name, toPnfEqProof (AllE(proof, Var v_name)) f1 f1'), v_name')
    | Exi (v_name, f1), Exi (v_name', f1') -> 
        let ExiE_assump = pickFreeAssumptionName [proof] "ExiE_assump"
        ExiE (ExiE_assump, proof, (v_name, ExiI (f1', toPnfEqProof (Assumption ExiE_assump) f1 f1', Var v_name', v_name')))
    | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

and rec fromPnfEqProof proof f_cur f_goal = proof
*)

module PNF

open ProofSyntax
open OccursFreeIn
open Substitute
open CNF
open ProofMacros
open NewNameFunctions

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
            let f1'_sub = substitute (Var v_name'') v_name' f1'
            AllI((v_name'', renameQuantifiersProof f1_sub f1'_sub (AllE(proof, Var v_name''))), v_name')
        | Exi (v_name, f1), Exi (v_name', f1') ->
            let ExiE_assump = newAssumptionName ()
            let v_name'' = newVariableName () 
            let f1_sub = substitute (Var v_name'') v_name f1
            let f1'_sub = substitute (Var v_name'') v_name' f1'
            ExiE (ExiE_assump, proof, (v_name'', ExiI (f1', renameQuantifiersProof f1_sub f1'_sub (Assumption ExiE_assump), Var v_name'', v_name')))
        | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)
    
    let f_renamed = renameQuantifiers f
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_renamed", makeVariableCreatorFun f proof "x_renamed"

    f_renamed, (fun proof -> renameQuantifiersProof (name_funs [proof]) f f_renamed proof), (fun proof -> renameQuantifiersProof (name_funs [proof]) f_renamed f proof)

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
        match f_cur, f_goal with
        | _ when f_cur = f_goal -> proof
        | Neg f1,  _ ->
            match f1 with
            | All (v_name, f1') -> 
                let v_name' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let box2_assump = newAssumptionName ()
                let l1 = proof
                let l2 = Assumption box1_assump
                let l3 = Var "x'"
                let f1'_sub = substitute (Var v_name') v_name f1'
                let l4 = Assumption box2_assump |> toPNFProof (Neg f1'_sub) (toPNFFormula (Neg f1'_sub))
                let l5 = ExiI (toPNFFormula (Neg f1'), l4, Var v_name', v_name)
                let l6 = NegE (l5, l2)
                let l7 = PBC ((box2_assump, Neg f1'_sub), l6)
                let l8 = AllI ((v_name', l7), v_name)
                let l9 = NegE (l8, l1)
                PBC ((box1_assump, Neg f_goal), l9)
            | Exi (v_name, f1') -> 
                let v_name' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let l1 = proof
                let f1'_sub = substitute (Var v_name') v_name f1'
                let l3 = Assumption box1_assump
                let l4 = ExiI (f1', l3, Var v_name', v_name)
                let l5 = NegE (l4, l1)
                let l6 = NegI ((box1_assump, f1'_sub), l5) |> toPNFProof (Neg f1'_sub) (toPNFFormula (Neg f1'_sub))
                AllI ((v_name', l6), v_name)
            | _ -> 
                let f1' = toPNFFormula f1
                let assump_n1 = newAssumptionName ()
                let negI_proof1 = NegE (fromPNFProof f1' f1 (Assumption assump_n1), proof)
                NegI ((assump_n1, f1'), negI_proof1)
                |> toPNFProof (Neg f1') f_goal
        | Con (f1, f2), _ ->
            match f1, f_goal with
            | All (v_name, f1'), All (_, sub_goal) ->
                let v_name' = newVariableName ()
                let l1 = proof
                let l2 = ConE1 l1
                let l3 = ConE2 l1
                //Var x'
                let l5 = AllE (l2, Var v_name')
                let l6 = ConI (l5, l3) |> toPNFProof (Con (substitute (Var v_name') v_name f1', f2)) (substitute (Var v_name') v_name sub_goal)
                AllI ((v_name', l6), v_name)
            | Exi (v_name, f1'), Exi (_, sub_goal) -> 
                let v_name' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let l1 = proof
                let l2 = ConE1 l1
                let l3 = ConE2 l1
                // Var v_name'
                let l5 = Assumption box1_assump
                let l6 = ConI (l5, l3) |> toPNFProof (Con (substitute (Var v_name') v_name f1', f2)) (substitute (Var v_name') v_name sub_goal)
                let l7 = ExiI (sub_goal, l6, Var v_name', v_name)
                ExiE (box1_assump, l2, (v_name', l7))
            | _->   
                match f2, f_goal with
                | All (v_name, f2'), All (_, sub_goal) ->
                    let v_name' = newVariableName ()
                    let l1 = proof
                    let l2 = ConE1 l1
                    let l3 = ConE2 l1
                    //Var x'
                    let l5 = AllE (l3, Var v_name')
                    let l6 = ConI (l2, l5) |> toPNFProof (Con (f1, substitute (Var v_name') v_name f2')) (substitute (Var v_name') v_name sub_goal)
                    AllI ((v_name', l6), v_name)
                | Exi (v_name, f2'), Exi (_, sub_goal) -> 
                    let v_name' = newVariableName ()
                    let box1_assump = newAssumptionName ()
                    let l1 = proof
                    let l2 = ConE1 l1
                    let l3 = ConE2 l1
                    // Var v_name'
                    let l5 = Assumption box1_assump
                    let l6 = ConI (l2, l5) |> toPNFProof (Con (f1, substitute (Var v_name') v_name f2')) (substitute (Var v_name') v_name sub_goal)
                    let l7 = ExiI (sub_goal, l6, Var v_name', v_name)
                    ExiE (box1_assump, l3, (v_name', l7))
                | _->  
                    let p1 = ConE1 proof
                    let p2 = ConE2 proof
                    let f1_goal = toPNFFormula f1
                    let f2_goal = toPNFFormula f2
                    ConI(toPNFProof f1 f1_goal p1, toPNFProof f2 f2_goal p2)
                    |> toPNFProof (Con (f1_goal, f2_goal)) f_goal
        | Dis (f1, f2), _ ->
            match f1, f_goal with
            | All (v_name, f1'), All (_, sub_goal) ->
                let v_name' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let box2_assump = newAssumptionName ()
                let f1'_sub = substitute (Var v_name') v_name f1'
                let l1 = proof
                let l2 = Assumption box1_assump
                // Var x'
                let l4 = AllE (l2, Var v_name')
                let l5 = DisI1 (l4, f2) |> toPNFProof (Dis (f1'_sub, f2)) (substitute (Var v_name') v_name sub_goal)
                let l6 = AllI ((v_name', l5), v_name)
                let l7 = Assumption box2_assump
                // Var x'
                let f1'_sub_pnf = toPNFFormula f1'_sub
                let l9 = DisI2 (f1'_sub_pnf, l7) |> toPNFProof (Dis (f1'_sub_pnf, f2)) (substitute (Var v_name') v_name sub_goal)
                let l10 = AllI ((v_name', l9), v_name) 
                DisE (l1, (box1_assump, l6), (box2_assump, l10))
            | Exi (v_name, f1'), Exi (_, sub_goal) -> 
                let v_name' = newVariableName ()
                let v_name'' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let box2_assump = newAssumptionName ()
                let box3_assump = newAssumptionName ()
                let f1'_sub = substitute (Var v_name') v_name f1'
                let f1'_sub'' = substitute (Var v_name'') v_name f1'
                let l1 = proof
                let l2 = Assumption box1_assump
                // Var x'
                let l4 = Assumption box2_assump
                let l5 = DisI1 (l4, f2) |> toPNFProof (Dis (f1'_sub, f2)) (substitute (Var v_name') v_name sub_goal)
                let l6 = ExiI (sub_goal, l5, Var v_name', v_name)
                let l7 = ExiE (box2_assump, l2, (v_name', l6))
                let l8 = Assumption box3_assump
                let f1'_sub_pnf = toPNFFormula f1'_sub''
                let l9 = DisI2 (f1'_sub_pnf, l8) |> toPNFProof (Dis (f1'_sub_pnf, f2)) (substitute (Var v_name'') v_name sub_goal)
                let l10 = ExiI (sub_goal, l9, Var v_name'', v_name)
                DisE (l1, (box1_assump, l7), (box3_assump, l10))
            | _-> 
                match f2, f_goal with
                | All (v_name, f2'), All (_, sub_goal) ->
                    let v_name' = newVariableName ()
                    let box1_assump = newAssumptionName ()
                    let box2_assump = newAssumptionName ()
                    let l1 = proof
                    let l2 = Assumption box1_assump
                    // Var x'
                    let f2'_sub = substitute (Var v_name') v_name f2'
                    let f2'_sub_pnf = toPNFFormula f2'_sub
                    let l4 = DisI1 (l2, f2'_sub) |> toPNFProof (Dis (f1, f2'_sub_pnf)) (substitute (Var v_name') v_name sub_goal)
                    let l5 = AllI ((v_name', l4), v_name)
                    let l6 = Assumption box2_assump
                    // Var x'
                    let l8 = AllE (l6, Var v_name')
                    let l9 = DisI2 (f1, l8) |> toPNFProof (Dis (f1, f2'_sub)) (substitute (Var v_name') v_name sub_goal)
                    let l10 = AllI ((v_name', l9), v_name)
                    DisE (l1, (box1_assump, l5), (box2_assump, l10))
                    // |> toPNFProof (All (v_name, Dis (f1, f2'))) f_goal
                | Exi (v_name, f2'), Exi (_, sub_goal) -> 
                    let v_name' = newVariableName ()
                    let v_name'' = newVariableName ()
                    let box1_assump = newAssumptionName ()
                    let box2_assump = newAssumptionName ()
                    let box3_assump = newAssumptionName ()
                    let f2'_sub = substitute (Var v_name') v_name f2'
                    let f2'_sub'' = substitute (Var v_name'') v_name f2'
                    let f2'_sub_pnf = toPNFFormula f2'_sub''
                    let l1 = proof
                    let l2 = Assumption box1_assump
                    let l3 = DisI1 (l2, f2'_sub_pnf) |> toPNFProof (Dis (f1, f2'_sub_pnf)) (substitute (Var v_name'') v_name sub_goal)
                    let l4 = ExiI (sub_goal, l3, Var v_name'', v_name)
                    let l5 = Assumption box2_assump
                    // Var x'
                    let l7 = Assumption box3_assump
                    let l8 = DisI2 (f1, l7) |> toPNFProof (Dis (f1, f2'_sub)) (substitute (Var v_name') v_name sub_goal)
                    let l9 = ExiI (sub_goal, l8, Var v_name', v_name)
                    let l10 = ExiE (box3_assump, l5, (v_name', l9))
                    DisE (l1, (box1_assump, l4), (box2_assump, l10))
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
            match f1, f_goal with
            | All (v_name, f1'), _ -> 
                let v_name' = newVariableName ()
                let v_name'' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let box2_assump = newAssumptionName ()
                let l1 = proof
                let l2 = Assumption box1_assump
                let l3 = Var "x'"
                let l4 = Assumption box2_assump
                let l5 = ExiI (Imp (f1', f2), l4, Var v_name', v_name) |> toPNFProof (Exi (v_name, Imp (f1', f2))) f_goal
                let l6 = NegE (l5, l2)
                let f1'_sub = substitute (Var v_name') v_name f1'
                let l7 = NegI ((box2_assump, Imp (f1'_sub ,f2)), l6)
                let l32 = negImpToDisNeg (Neg (Imp (f1'_sub, f2))) newAssumptionName l7
                let l33 = AllI ((v_name', l32), v_name)
                let l34 = AllE (l33, Var v_name)
                let l35 = ConE2 l34
                let l36 = Var "x'" 
                let l37 = AllE (l33, Var v_name'')
                let l38 = ConE1 l37
                let l39 = AllI ((v_name'', l38), v_name)
                let l40 = ImpE (l1, l39)
                let l41 = NegE (l40, l35)
                PBC ((box1_assump, Neg f_goal), l41)
            | Exi (v_name, f1'), All (_, sub_goal) -> 
                let v_name' = newVariableName ()
                let box1_assump = newAssumptionName ()
                let l1 = proof
                let l2 = Var "x'"
                let l3 = Assumption box1_assump
                let f1'_sub = substitute (Var v_name') v_name f1'
                let l4 = ExiI (f1', l3, Var v_name', v_name)
                let l5 = ImpE (l1, l4)
                let l6 = ImpI ((box1_assump, f1'_sub), l5) |> toPNFProof (Imp (f1'_sub, f2)) (substitute (Var v_name') v_name sub_goal)
                AllI ((v_name', l6), v_name)
            | _->  
                match f2, f_goal with
                | All (v_name, f2'), All (_, sub_goal) -> 
                    let v_name' = newVariableName ()
                    let f2'_sub = substitute (Var v_name') v_name f2'
                    let box1_assump = newAssumptionName ()
                    let l1 = proof
                    let l2 = Var "x'"
                    let l3 = Assumption box1_assump
                    let l4 = ImpE (l1, l3)
                    let l5 = AllE (l4, Var v_name')
                    let l6 = ImpI ((box1_assump, f1), l5) |> toPNFProof (Imp (f1, f2'_sub)) (substitute (Var v_name') v_name sub_goal)
                    AllI ((v_name', l6), v_name)
                | Exi (v_name, f2'), Exi (_, sub_goal) ->
                    let v_name' = newVariableName ()
                    let v_name'' = newVariableName ()
                    let box1_assump = newAssumptionName ()
                    let box2_assump = newAssumptionName ()
                    let box3_assump = newAssumptionName ()    
                    let l1 = proof
                    let l2 = Assumption box1_assump
                    let l3 = Var "x'"
                    let l4 = Assumption box2_assump
                    let l5 = ExiI (Imp (f1, f2'), l4, Var v_name', v_name) |> toPNFProof (Exi (v_name, Imp (f1, f2'))) f_goal
                    let l6 = NegE (l5, l2)
                    let f2'_sub = substitute (Var v_name') v_name f2'
                    let l7 = NegI ((box2_assump, Imp (f1, f2'_sub)), l6)
                    let l32 = negImpToDisNeg (Neg (Imp (f1, f2'_sub))) newAssumptionName l7
                    let l33 = AllI ((v_name', l32), v_name)
                    let l34 = AllE (l33, Var v_name)
                    let l35 = ConE1 l34
                    let l36 = ImpE (l1, l35) 
                    let l37 = Var "x'" 
                    let l38 = Assumption box3_assump
                    let l39 = AllE (l33, Var v_name'')
                    let l40 = ConE2 l39
                    let l41 = NegE (l38, l40)
                    let l42 = ExiE (box3_assump, l36, (v_name'', l41))
                    PBC ((box1_assump, Neg f_goal), l42)
                | _-> 
                    let f1' = toPNFFormula f1
                    let f2' = toPNFFormula f2
                    let ImpI_assump1 = newAssumptionName ()
                    let rec_proof1 = fromPNFProof f1' f1 (Assumption ImpI_assump1)
                    let rec_proof2 = toPNFProof f2 f2' (ImpE (proof, rec_proof1))
                    ImpI((ImpI_assump1, f1'), rec_proof2)
                    |> toPNFProof (Imp (f1', f2')) f_goal
        | All (v_name, f1), All (_, f1') -> 
            let v_name' = newVariableName ()
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            let alli_proof = toPNFProof f1_sub f1'_sub (AllE(proof, Var v_name'))
            AllI((v_name', alli_proof), v_name)
        | Exi (v_name, f1), Exi (_, f1') -> 

            let ExiE_assump = newAssumptionName ()
            let v_name' = newVariableName ()
            let f1_sub = substitute (Var v_name') v_name f1
            let f1'_sub = substitute (Var v_name') v_name f1'
            let rec_proof = toPNFProof f1_sub f1'_sub (Assumption ExiE_assump)
            let exiE_proof = ExiI (f1', rec_proof, Var v_name', v_name)
            ExiE (ExiE_assump, proof, (v_name', exiE_proof))
        | _ -> failwithf "%s and %s differ but match no patterns" (ppFormula f_cur) (ppFormula f_goal)

    and fromPNFProof (newAssumptionName, newVariableName) f_cur f_goal proof =
        let fromPNFProof = fromPNFProof (newAssumptionName, newVariableName)
        let toPNFProof = toPNFProof (newAssumptionName, newVariableName)
        match f_cur with
        | _ when f_cur = f_goal -> proof
        | All (v_name, f1) -> 
            let v_name' = newVariableName ()
            match f1, f_goal with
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
         toPNFProof (name_funs [f_renamed_proof]) f_renamed f_PNF f_renamed_proof
    let fromPNFProof proof =
        let f_renamed_proof = fromPNFProof (name_funs [proof]) f_PNF f_renamed proof
        fromRenamed f_renamed_proof
    f_PNF, toPNFProof, fromPNFProof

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
            let _, toCNFProof, _ = toCNF f_cur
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
            let _, _, fromCNFProof = toCNF f_goal
            fromCNFProof proof

    let f_PNF, toPNF, fromPNF = toPNF f
    let f_PCNF = toPCNFFormula f_PNF
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_PCNF", makeVariableCreatorFun f proof "x_PCNF"

    let toPNFProof proof =
         let f_PNF_proof = toPNF proof
         toPCNFProof (name_funs [f_PNF_proof]) f_PNF f_PCNF f_PNF_proof
    let fromPNFProof proof =
        let f_PNF_proof = fromPCNFProof (name_funs [proof]) f_PCNF f_PNF proof
        fromPNF f_PNF_proof
    f_PCNF, toPNFProof, fromPNFProof

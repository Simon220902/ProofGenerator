module PNF
(*
let negExiRev (phi : Formula) (v_name': VarName) (proof : Proof) =
    let box1_assump = pickFreeAssumptionName [proof] "box1_assump"
    let box2_assump = pickFreeAssumptionName [proof] "box2_assump"
    let v_name, f1 =
        match phi with
        | All (v_name, Neg f1) -> v_name,f1
        | _ -> failwithf "Expecting All (..., Neg ...) but got %s" (ppFormula phi)
    let l1 = proof
    let l2 = Assumption box1_assump
    let l3 = Var "x'"
    let l4 = Assumption box2_assump
    let l5 = AllE (l1, Var v_name')
    let l6 = NegE (l4, l5)
    let l7 = ExiE (box2_assump, l2, (v_name', l6))
    NegI ((box1_assump, Neg (Exi (v_name, f1))), l7)

let negAllRev (phi : Formula) (v_name': VarName) (proof : Proof) =
    let box1_assump = pickFreeAssumptionName [proof] "box1_assump"
    let box2_assump = pickFreeAssumptionName [proof] "box2_assump"
    let v_name, f1 =
        match phi with
        | Exi (v_name, Neg f1) -> v_name,f1
        | _ -> failwithf "Expecting Exi (..., Neg ...) but got %s" (ppFormula phi)
    let l1 = proof
    let l2 = Assumption box1_assump
    let l3 = Var "x'"
    let l4 = Assumption box2_assump
    let l5 = AllE (l2, Var v_name')
    let l6 = NegE (l5, l4)
    let l7 = ExiE (box2_assump, l1, (v_name', l6))
    NegI ((box1_assump, Neg (All (v_name, f1))), l7)
*)
(*
let rec toPNFProof (newAssumptionName, newVariableName) f_cur f_goal proof =
    let fromPNFProof = fromPNFProof (newAssumptionName, newVariableName)
    let toPNFProof = toPNFProof (newAssumptionName, newVariableName)
    // printfn "toPnfEqProof: %s to %s" (ppFormula f_cur) (ppFormula f_goal)
    match f_cur, f_goal with
    | _ when f_cur = f_goal -> proof
    | Eq _, Eq _
    | Pred _, Pred _ -> proof
    | Neg f1,  _ ->
        match f1, f_goal with
        | All (v_name, f1'), Exi (_, f1'') -> 
            let v_name' = newVariableName ()
            let box1_assump, box2_assump = newAssumptionName (), newAssumptionName ()
            let f1'_sub = substitute (Var v_name') v_name f1'
            let l1 = proof
            let l2 = Assumption box1_assump
            let l3 = toPNFProof (Neg f1'_sub) (toPNF (Neg f1'_sub)) (Assumption box2_assump)
            let l4 = ExiI (f1'', l3, Var v_name', v_name)
            let l5 = NegE (l4, l2)
            let l6 = PBC ((box2_assump, Neg f1'_sub), l5)
            let l7 = AllI ((v_name', l6), v_name)
            let l8 = NegE (l7, l1)
            PBC ((box1_assump, Neg f_goal), l8)
        | Exi (v_name, f1'),_ -> 
            let v_name' = newVariableName ()
            let box1_assump = newAssumptionName ()
            let l1 = proof
            let l3 = Assumption box1_assump
            let l4 = ExiI (f1', l3, Var v_name', v_name)
            let l5 = NegE (l4, l1)
            let f1'' = substitute (Var v_name') v_name f1'
            let l6 = toPNFProof (Neg f1'') (toPNF (Neg f1'')) (NegI ((box1_assump, f1''), l5))
            AllI ((v_name', l6), v_name)
        | _ -> 
            let f1' = toPNF f1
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
                let f1_goal = toPNF f1
                let f2_goal = toPNF f2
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
                let f1' = toPNF f1
                let f2' = toPNF f2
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
                let f1' = toPNF f1
                let f2' = toPNF f2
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

            let f1''pnf = toPNF f1''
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
                let f1''pnf = toPNF f1''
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
            let f1''pnf = toPNF f1''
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
                let f1''pnf = toPNF f1''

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
*)

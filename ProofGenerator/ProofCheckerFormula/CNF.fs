module CNF

open ProofSyntax

// Phi -||- Psi, where Psi is in CNF.
// Psi = CNF(NNF(IMPL_FREE(Phi)))
let rec implFreeFormula formula = 
    match formula with
    | Top | Bot | Pred _ -> formula
    | Neg f -> Neg (implFreeFormula f)
    | Con (f1, f2) -> Con (implFreeFormula f1, implFreeFormula f2)
    | Dis (f1, f2) -> Dis (implFreeFormula f1, implFreeFormula f2)
    | Imp (f1, f2) -> Dis (Neg (implFreeFormula f1), implFreeFormula f2)
    | _ -> failwith "Can only handle propositional fragment right now."

let rec fromImplFree impl_free_formula formula proof_of_impl_free_formula : Proof =
    match (impl_free_formula, formula) with
    | _ when impl_free_formula = formula -> proof_of_impl_free_formula
    | (Dis (Neg (if1), if2), Imp (f1, f2)) ->
        (*
            THIS IS A BIT FUCKERY
            ~if1 \/ if2 |- f1 -> f2
            ~if1 \/ if2      by proof_of_impl_free_formula
            neg_if1_to_neg_f1_dis_f2_proof
                ~if1             assumption
                ~f1              by implFreeToImpl(~if1, ~f1, ...)
                ~f1  \/ f2       by dis_i1
            f2_to_neg_f1_dis_f2_proof
                if2              asssumption
                f2               by implFreeToImpl(if2, f2, ...)
                ~f1  \/ f2       by dis_i2
            ~f1  \/ f2       by dis_e
            
            Pretty sure about this section
            neg_f1_to_f1_impl_f2_proof
                ~f1              assumption
                f1               assumption
                bot              by neg_e ...
                f2               by bot_e
                f1 -> f2         by imp_i
            f2_to_f1_impl_f2_proof
                f2               assumption
                f1               assumption
                f2               copy
                f1 -> f2         by imp_i
            f1 -> f2         by dis_e
        *)
        let box1_assump = pickFreeAssumptionName [proof_of_impl_free_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_impl_free_formula] "box2"
        let box1 = //neg_if1_to_neg_f1_dis_f2_proof
            let neg_if1_proof = Assumption box1_assump
            let neg_f1_proof = fromImplFree (Neg if1) (Neg f1) neg_if1_proof
            DisI1 (neg_f1_proof, f2)
        let box2 = //f2_to_neg_f1_dis_f2_proof
            let if2_proof = Assumption box2_assump
            let f2_proof = fromImplFree if2 f2 if2_proof
            DisI2 (Neg f1, f2_proof)
        let neg_f1_dis_f2_proof =
            DisE (proof_of_impl_free_formula, (box1_assump, box1), (box2_assump, box2))
        let imp_assump = pickFreeAssumptionName [proof_of_impl_free_formula; neg_f1_dis_f2_proof] "imp"
        let box3_assump = pickFreeAssumptionName [proof_of_impl_free_formula; neg_f1_dis_f2_proof] "box1"
        let box4_assump = pickFreeAssumptionName [proof_of_impl_free_formula; neg_f1_dis_f2_proof] "box2"
        let neg_f1_to_f1_impl_f2_proof =
            let neg_f1_proof = Assumption box4_assump
            let f1_proof = Assumption imp_assump
            let bot_proof = NegE (f1_proof, neg_f1_proof)
            let f2_proof = BotE (bot_proof, f2)
            ImpI ((imp_assump, f1), f2_proof)
        let f2_to_f1_impl_f2_proof =
            let f2_proof = Assumption box4_assump
            ImpI ((imp_assump, f1), f2_proof)
        DisE (neg_f1_dis_f2_proof, (box4_assump, neg_f1_to_f1_impl_f2_proof), (box4_assump, f2_to_f1_impl_f2_proof))
    | (Dis (if1, if2), Dis (f1, f2)) ->
        (*
            if1 \/ if2 |- f1 \/ f2
            
            if1_to_f1_dis_f2_proof
                if1
                f1
                f1 \/ f2
            if2_to_f1_dis_f2_proof
                if2
                f2
                f1 \/ f2
            f1 \/ f2  
        *)
        let box1_assump = pickFreeAssumptionName [proof_of_impl_free_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_impl_free_formula] "box2"
        let if1_to_f1_dis_f2_proof =
            let f1_proof = fromImplFree if1 f1 (Assumption box1_assump)
            DisI1 (f1_proof, f2)
        let if2_to_f1_dis_f2_proof =
            let f2_proof = fromImplFree if2 f2 (Assumption box2_assump)
            DisI2 (f1, f2_proof)
        DisE (proof_of_impl_free_formula, (box1_assump, if1_to_f1_dis_f2_proof), (box2_assump, if2_to_f1_dis_f2_proof))
        (*let l1 = proof_of_impl_free_formula
        let l2 = Assumption "if1"
        let l3 = implFreeToImpl if1 f1 l2
        let l4 = DisI1 (l3, f2)
        let l5 = Assumption "if2"
        let l6 = implFreeToImpl if2 f2 l5
        let l7 = DisI2 (f1, l6)
        let l8 = DisE (l1, ("if1", l4), ("if2", l6))
        l8*)
    | (Con (if1, if2), Con (f1, f2)) ->
        ConI ((fromImplFree if1 f1 (ConE1 proof_of_impl_free_formula)), (fromImplFree if2 f2 (ConE2 proof_of_impl_free_formula)))
    | (Neg if1, Neg f1) ->
        let PBC_assump = pickFreeAssumptionName [proof_of_impl_free_formula] "PBC_assump"
        let l1 = proof_of_impl_free_formula
        let l2 = Assumption PBC_assump
        let l3 = DblNegE f1 l2
        let l4 = toImplFree f1 if1 l3
        let l5 = NegE (l4, l1)
        let l6 = PBC ((PBC_assump, Neg (Neg f1)), l5)
        l6
    | _ -> failwithf "fromImplFree gone bad impl_free_formula: %s, formula: %s" (ppFormula impl_free_formula) (ppFormula formula)

and toImplFree formula impl_free_formula proof_of_formula : Proof =
    match (formula, impl_free_formula) with
    | _ when formula = impl_free_formula -> proof_of_formula
    | (Neg f, Neg impl_free_f) ->
        (* 
            ~(f) |- ~(Impl_free(f))
            1 ~(f)                     by proof_of_formula
            2 ~(~(ImplFree(f)))        assumption
            3 ImplFree(f)              by DblNegE 2
            4 f                        by ImplFreeInverse 3
            5 Bot                        by NegE 4,1
            6 ~(ImplFree(f))           by PBC 2-5
        *)
        let PBC_assump = pickFreeAssumptionName [proof_of_formula] "neg_neg_impl_free_phi"
        let l1 = proof_of_formula
        let l2 = Assumption PBC_assump
        let l3 = DblNegE impl_free_f l2
        let l4 = fromImplFree impl_free_f f l3
        let l5 = NegE (l4, l1)
        let l6 = PBC ((PBC_assump, Neg (Neg impl_free_f)), l5)
        l6
    | (Con (f1, f2), Con (impl_free_f1, impl_free_f2)) ->
        let proof_f1' = toImplFree f1 impl_free_f1 (ConE1 proof_of_formula)
        let proof_f2' = toImplFree f2 impl_free_f2 (ConE2 proof_of_formula)
        ConI (proof_f1', proof_f2')
    | (Dis (f1, f2), Dis (impl_free_f1, impl_free_f2)) ->
        let box1_assump = pickFreeAssumptionName [proof_of_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula] "box2"
        let l1 = proof_of_formula
        let l2 = Assumption box1_assump
        let l3 = toImplFree f1 impl_free_f1 l2
        let box1 = DisI1 (l3, impl_free_f2)
        let l4 = Assumption box2_assump
        let l5 = toImplFree f2 impl_free_f2 l4
        let box2 = DisI2 (impl_free_f1, l5)
        DisE (l1, (box1_assump, box1), (box2_assump, box2))
        
    | (Imp (f1, f2), Dis (Neg impl_free_f1, impl_free_f2)) ->
        (*
            f1 => f2 |- ~if1 \/ if2
            
            f1 => f2      f1_impl_f2_proof
            f1 \/ ~f1     LEM
            
            f1_to_neg_if1_dis_if2
                f1            assumption
                f2            imp_e
                if2           imp_to_impl_free f2
                ~if1 \/ if2   disi2...
            neg_f1_to_neg_if1_dis_if2
                ~f1            assumption
                ~if1 \/ if2   disi1...
            
            ~if1 \/ if2 dise 
        *)
        let box1_assump = pickFreeAssumptionName [proof_of_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula] "box2"
        let l1 = proof_of_formula
        let l2 = LEM f1
        let l3 = Assumption box1_assump
        let l4 = ImpE (l1, l3) // f2
        let l5 = toImplFree f2 impl_free_f2 l4
        let box1 = DisI2 (Neg impl_free_f1, l5)
        let l6 = Assumption box2_assump
        let l7 = toImplFree (Neg f1) (Neg impl_free_f1) l6
        let box2 = DisI1 (l7, impl_free_f2)
        let l9 = DisE (l2, (box1_assump, box1), (box2_assump, box2))
        l9
    | (contains_imp, without_imp) -> failwithf "The formula containing implications is not equivelent to the formula without implications: %s≢%s" (ppFormula formula) (ppFormula impl_free_formula)

let rec NNFFormula formula =
    match formula with
    | Neg Top | Neg Bot | Top | Bot | Pred (_, _)
    | Neg (Pred (_, _)) -> formula
    | Neg (Neg f) -> NNFFormula f
    | Con (f1, f2) -> Con (NNFFormula f1, NNFFormula f2)
    | Dis (f1, f2) -> Dis (NNFFormula f1, NNFFormula f2)
    | Neg (Con (f1, f2)) -> Dis (NNFFormula (Neg f1), NNFFormula (Neg f2))
    | Neg (Dis (f1, f2)) -> Con (NNFFormula (Neg f1), NNFFormula (Neg f2))
    | _ -> failwithf "NNF expects formula to consist only of propositional connectives and be implication free: %s" (ppFormula formula)

let rec toNNF formula nnf_formula proof_of_formula =
    match (formula, nnf_formula) with
    | _ when formula = nnf_formula -> proof_of_formula
    | (Neg (Neg f), f_nnf) ->
        let proof_of_f = DblNegE f proof_of_formula
        toNNF f f_nnf proof_of_f

    | (Con (f1, f2), Con (f1_nnf, f2_nnf)) -> 
        let proof1 = toNNF f1 f1_nnf (ConE1 proof_of_formula)
        let proof2 = toNNF f2 f2_nnf (ConE2 proof_of_formula)
        ConI (proof1, proof2)
    | (Dis (f1, f2), Dis (f1_nnf, f2_nnf)) -> 
        let box1_assump = pickFreeAssumptionName [proof_of_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula] "box2"
        let l1 = proof_of_formula
        let l2 = Assumption box1_assump
        let l3 = toNNF f1 f1_nnf l2
        let l4 = DisI1 (l3, f2_nnf)
        let l5 = Assumption box2_assump
        let l6 = toNNF f2 f2_nnf l5
        let l7 = DisI2 (f1_nnf, l6)
        let l8 = DisE (l1, (box1_assump, l4), (box2_assump, l7))
        l8
    | (Neg (Con (f1, f2)), Dis (neg_f1_nnf, neg_f2_nnf)) -> 
        let l1 = DeMorgansLawNegConForward f1 f2 proof_of_formula
        let box1_assump = pickFreeAssumptionName [proof_of_formula; l1] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula; l1] "box2"
        let l2 = Assumption box1_assump
        let l3 = toNNF (Neg f1) neg_f1_nnf l2
        let box1 = DisI1 (l3, neg_f2_nnf)
        let l4 = Assumption box2_assump
        let l5 = toNNF (Neg f2) neg_f2_nnf l4
        let box2 = DisI2 (neg_f1_nnf, l5)
        DisE (l1, (box1_assump, box1), (box2_assump, box2))
        
    | (Neg (Dis (f1, f2)), Con (neg_f1_nnf, neg_f2_nnf)) ->
        let neg_f1_con_neg_f2_proof = DeMorgansLawNegDisForward f1 f2 proof_of_formula
        let neg_f1_to_NNF_proof =
            toNNF (Neg f1) neg_f1_nnf (ConE1 neg_f1_con_neg_f2_proof)
        let neg_f2_to_NNF_proof =
            toNNF (Neg f2) neg_f2_nnf (ConE2 neg_f1_con_neg_f2_proof)
        ConI (neg_f1_to_NNF_proof, neg_f2_to_NNF_proof)
    | _ -> failwithf "NNF expects formula to consist only of propositional connectives and be implication free: %s" (ppFormula formula)

let rec fromNNF nnf_formula formula proof_of_NNF_formula =
    match (nnf_formula, formula) with
    | _ when formula = nnf_formula -> proof_of_NNF_formula
    | (f_nnf, Neg (Neg f)) ->
        let proof_of_f = fromNNF f_nnf f proof_of_NNF_formula
        DblNegI f proof_of_f
    | (Con (f1_nnf, f2_nnf), Con (f1, f2)) ->
        let proof1 = fromNNF f1_nnf f1 (ConE1 proof_of_NNF_formula)
        let proof2 = fromNNF f2_nnf f2 (ConE2 proof_of_NNF_formula)
        ConI (proof1, proof2)
    | (Dis (f1_nnf, f2_nnf), Dis (f1, f2)) ->
        let box1_assump = pickFreeAssumptionName [proof_of_NNF_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_NNF_formula] "box2"
        let l1 = proof_of_NNF_formula
        let l2 = Assumption box1_assump
        let l3 = fromNNF f1_nnf f1 l2
        let l4 = DisI1 (l3, f2)
        let l5 = Assumption box2_assump
        let l6 = fromNNF f2_nnf f2 l5
        let l7 = DisI2 (f1, l6)
        let l8 = DisE (l1, (box1_assump, l4), (box2_assump, l7))
        l8
    | (Dis (neg_f1_nnf, neg_f2_nnf), Neg (Con (f1, f2))) ->
        let box1_assump = pickFreeAssumptionName [proof_of_NNF_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_NNF_formula] "box2"
        let box1 =
            let neg_f1_proof = fromNNF neg_f1_nnf (Neg f1) (Assumption box1_assump)
            DisI1 (neg_f1_proof, Neg f2)
        let box2 =
            let neg_f2_proof = fromNNF neg_f2_nnf (Neg f2) (Assumption box2_assump)
            DisI2 (Neg f1, neg_f2_proof)
        let neg_f1_dis_neg_f2_proof = DisE (proof_of_NNF_formula, (box1_assump, box1), (box2_assump, box2))
        DeMorgansLawNegConBackward f1 f2 neg_f1_dis_neg_f2_proof

    | (Con (neg_f1_nnf, neg_f2_nnf), Neg (Dis (f1, f2))) ->
        let neg_f1_proof = fromNNF neg_f1_nnf (Neg f1) (ConE1 proof_of_NNF_formula)
        let neg_f2_proof = fromNNF neg_f2_nnf (Neg f2) (ConE2 proof_of_NNF_formula)
        let neg_f1_con_neg_f2_proof = ConI (neg_f1_proof, neg_f2_proof)
        DeMorgansLawNegDisBackward f1 f2 neg_f1_con_neg_f2_proof
        
    | _ -> failwithf "NNF expects formula to consist only of propositional connectives and be implication free: %s" (ppFormula formula)

let rec DISTRFormula f1 f2 =
    match (f1, f2) with
    | (Con (f11, f12), _) -> Con (DISTRFormula f11 f2, DISTRFormula f12 f2)
    | (_, Con (f21, f22)) -> Con (DISTRFormula f1 f21, DISTRFormula f1 f22)
    | (_, _) -> Dis (f1, f2)
    
let rec CNFFormula formula =
    match formula with
    | Neg Top | Neg Bot | Top | Bot | Pred (_, _)
    | Neg (Pred (_, _)) -> formula
    | Con (f1, f2) -> Con (CNFFormula f1, CNFFormula f2)
    | Dis (f1, f2) -> DISTRFormula (CNFFormula f1) (CNFFormula f2)
    | _ -> failwith "We expect formula given to CNF to onlyy consists of propositional connectives and on NNF: %s "

let rec toDISTR formula distr_formula proof_of_formula =
    match (formula, distr_formula) with
    | _ when formula = distr_formula -> proof_of_formula
    | (Dis ((Con (f11, f12)), f2), Con (distr_f11_f2, distr_f12_f2)) ->
        let box1_assump = pickFreeAssumptionName [proof_of_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula] "box2"
        let l1 = proof_of_formula
        let box1 =
            let l2 = Assumption box1_assump
            let l3 = ConE1 l2
            let l4 = DisI1 (l3, f2)
            let l5 = toDISTR (Dis (f11, f2)) distr_f11_f2 l4
            let l6 = ConE2 l2
            let l7 = DisI1 (l6, f2)
            let l8 = toDISTR (Dis (f12, f2)) distr_f12_f2 l7
            ConI (l5, l8)
        let box2 =
            let l9 = Assumption box2_assump
            let l10 = DisI2 (f11, l9)
            let l11 = toDISTR (Dis (f11, f2)) distr_f11_f2 l10
            let l12 = DisI2 (f12, l9)
            let l13 = toDISTR (Dis (f12, f2)) distr_f12_f2 l12
            ConI (l11, l13)
        DisE (l1, (box1_assump, box1), (box2_assump, box2))
    | (Dis (f1, (Con (f21, f22))), Con (distr_f1_f21, distr_f1_f22)) ->
        let box1_assump = pickFreeAssumptionName [proof_of_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula] "box2"
        let l1 = proof_of_formula
        let box1 =
            let l2 = Assumption box1_assump 
            let l3 = DisI1 (l2, f21)
            let l4 = toDISTR (Dis (f1, f21)) distr_f1_f21 l3 
            let l5 = DisI1 (l2, f22) 
            let l6 = toDISTR (Dis (f1, f22)) distr_f1_f22 l5 
            ConI (l4, l6)
        let box2 =
            let l7 = Assumption box2_assump //Con (f21, f22)
            let l8 = ConE1 l7
            let l9 = DisI2 (f1, l8)
            let l10 = toDISTR (Dis (f1, f21)) distr_f1_f21 l9
            let l11 = ConE2 l7
            let l12 = DisI2 (f1, l11)
            let l13 = toDISTR (Dis (f1, f22)) distr_f1_f22 l12
            ConI (l10, l13)
        DisE (l1, (box1_assump, box1), (box2_assump, box2))
    | _ -> failwithf "toDISTR only expects propositional connectives or formulas on CNF! %s | distr_formula %s" (ppFormula formula) (ppFormula distr_formula)

let rec toCNF formula cnf_formula proof_of_formula =
    match (formula, cnf_formula) with
    | _ when formula = cnf_formula -> proof_of_formula
    | (Con (f1, f2), Con (cnf1, cnf2)) ->
        let proof_cnf1 = toCNF f1 cnf1 (ConE1 proof_of_formula)
        let proof_cnf2 = toCNF f2 cnf2 (ConE2 proof_of_formula)
        ConI (proof_cnf1, proof_cnf2)
    | (Dis (f1, f2), Con (_, _)) ->
        let cnf1 = CNFFormula f1
        let cnf2 = CNFFormula f2
        let box1_assump = pickFreeAssumptionName [proof_of_formula] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_formula] "box2"
        let l1 = proof_of_formula
        let box1 =
            let l2 = Assumption box1_assump
            let l3 = toCNF f1 cnf1 l2
            DisI1 (l3, cnf2)
        let box2 =
            let l4 = Assumption box2_assump
            let l5 = toCNF f2 cnf2 l4
            DisI2 (cnf1, l5)
        let cnf1_dis_cnf2 = DisE (l1, (box1_assump, box1), (box2_assump, box2))
        // if (DISTRFormula f1 f2) <> cnf_formula then failwith "OH NO THEY WERE DIFFERENT"
        toDISTR (Dis (cnf1, cnf2)) cnf_formula cnf1_dis_cnf2
    | _ -> failwithf "CNF only expects propositional connectives or formulas on NNF! %s" (ppFormula formula)

let rec fromDISTR distr_formula formula proof_of_distr_formula =
    match (distr_formula, formula) with
    | _ when formula = distr_formula -> proof_of_distr_formula
    | (Con (distr_f11_f2, distr_f12_f2), Dis ((Con (f11, f12)), f2)) ->
        let l1 = proof_of_distr_formula
        let l2 = fromDISTR distr_f11_f2 (Dis (f11, f2)) (ConE1 proof_of_distr_formula)
        let l3 = fromDISTR distr_f12_f2 (Dis (f12, f2)) (ConE2 proof_of_distr_formula)
        let box1_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box1"
        let box2_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box2"
        let box3_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box3"
        let box4_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box4"
        let box3 =
            let l4 = Assumption box3_assump
            let box1 =
                let l5 = Assumption box1_assump
                let l6 = ConI (l4, l5)
                DisI1 (l6, f2)
            let box2 =
                let l7 = Assumption box2_assump
                DisI2 (Con (f11, f12), l7)
            DisE (l3, (box1_assump, box1), (box2_assump, box2))
        let box4 =
            let l8 = Assumption box4_assump
            DisI2 (Con (f11, f12), l8)
        DisE (l2, (box3_assump, box3), (box4_assump, box4))
    | (Con (distr_f1_f21, distr_f1_f22), Dis (f1, (Con (f21, f22)))) ->
        let l1 = proof_of_distr_formula
        let l2 = fromDISTR distr_f1_f21 (Dis (f1, f21)) (ConE1 proof_of_distr_formula)
        let l3 = fromDISTR distr_f1_f22 (Dis (f1, f22)) (ConE2 proof_of_distr_formula)
        let box1_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box1"
        let box2_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box2"
        let box3_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box3"
        let box4_assump = pickFreeAssumptionName [l1 ; l2 ; l3] "box4"
        let box1 =
            let l4 = Assumption box1_assump
            DisI1 (l4, Con (f21, f22))
        let box4 =
            let l5 = Assumption box4_assump
            let box2 =
                let l6 = Assumption box2_assump
                DisI1 (l6, Con (f21, f22))
            let box3 =
                let l7 = Assumption box3_assump
                let l8 = ConI (l5, l7)
                DisI2 (f1, l8)
            DisE (l3, (box2_assump, box2), (box3_assump, box3))
        DisE (l2, (box1_assump, box1), (box4_assump, box4))
    | _ -> failwithf "fromDISTR only expects propositional connectives or formulas already distributre! distr_formula %s | target formula %s" (ppFormula distr_formula) (ppFormula formula)

let rec fromCNF cnf_formula formula proof_of_CNF_formula =
    match (cnf_formula, formula) with
    | _ when cnf_formula = formula -> proof_of_CNF_formula
    | (Con (cnf1, cnf2), Con (f1, f2)) ->
        let proof_f1 = fromCNF cnf1 f1 (ConE1 proof_of_CNF_formula)
        let proof_f2 = fromCNF cnf2 f2 (ConE2 proof_of_CNF_formula)
        ConI (proof_f1, proof_f2)
    | (Con (distr_cnf1, distr_cnf2), Dis (f1, f2)) ->
        let cnf1 = CNFFormula f1
        let cnf2 = CNFFormula f2
        let cnf1_dis_cnf2 = fromDISTR cnf_formula (Dis (cnf1, cnf2)) proof_of_CNF_formula
        let box1_assump = pickFreeAssumptionName [proof_of_CNF_formula ; cnf1_dis_cnf2] "box1"
        let box2_assump = pickFreeAssumptionName [proof_of_CNF_formula ; cnf1_dis_cnf2] "box2"
        let l1 = cnf1_dis_cnf2
        let box1 =
            let l2 = Assumption box1_assump
            let l3 = fromCNF cnf1 f1 l2
            DisI1 (l3, f2)
        let box2 =
            let l4 = Assumption box2_assump
            let l5 = fromCNF cnf2 f2 l4
            DisI2 (f1, l5) 
        DisE (l1, (box1_assump, box1), (box2_assump, box2))
    | _ -> failwithf "fromCNF only expects propositional connectives or formulas already on CNF! CNF formula %s | target formula %s" (ppFormula cnf_formula) (ppFormula formula)

let putFormulaOnCNF formula proof_of_formula : Proof =
    let impl_free_formula = implFreeFormula formula
    let nnf_formula = NNFFormula impl_free_formula
    let cnf_formula = CNFFormula nnf_formula
    
    let toCNFProof =
        let toImplFreeProof = toImplFree formula impl_free_formula proof_of_formula
        let toNNFProof = toNNF impl_free_formula nnf_formula toImplFreeProof
        toCNF nnf_formula cnf_formula toNNFProof
    toCNFProof

//                                  (CNF_formula, (to_cnf_proof, from_cnf_proof))
let CNFFormulaEquivalence formula : Formula * (ProofSchema* ProofSchema) =
    let impl_free_formula = implFreeFormula formula
    let nnf_formula = NNFFormula impl_free_formula
    let cnf_formula = CNFFormula nnf_formula
    let pred_fun_arities = extractPredFunArities formula

    let toCNFProofSchema =
        let antecedents = Map.ofList [("Premise", formula)]
        let succedent = cnf_formula
        let toCNFProof =
            let toImplFreeProof = toImplFree formula impl_free_formula (Assumption "Premise")
            let toNNFProof = toNNF impl_free_formula nnf_formula toImplFreeProof
            toCNF nnf_formula cnf_formula toNNFProof
        (pred_fun_arities, antecedents, succedent, toCNFProof)
        
    let fromCNFProofSchema =
        let antecedents = Map.ofList [("Premise", cnf_formula)]
        let succedent = formula
        let fromCNFProof = 
            let fromCNFProof = fromCNF cnf_formula nnf_formula (Assumption "Premise")
            let fromNNFProof = fromNNF nnf_formula impl_free_formula fromCNFProof
            fromImplFree impl_free_formula formula fromNNFProof
        (pred_fun_arities, antecedents, succedent, fromCNFProof)

    (cnf_formula, (toCNFProofSchema, fromCNFProofSchema))


// type ContinueOrValid<'a> = Continue of 'a | Valid

// let validCNFFormula cnf_formula : bool =
//     let rec accumulateDisjunctions cnf_formula disjunctions : Formula list =
//         match cnf_formula with
//         | Con (f1, f2) ->
//             accumulateDisjunctions f1 disjunctions
//             |> accumulateDisjunctions f2
//         | Dis _ | Top | Bot | Neg (Pred _)| Pred _ -> cnf_formula
//         | _ -> failwith "SubFormula not a conjunction, disjunction or literal"
    
//     // the bool in the set indicates whether we have seen that pred name in negated form or non-negated form.
//     // I.e. ~P would be (false, "P") and P would be (true, "P")
//     let rec validDisjunction already_seen_literals formula : ContinueOrValid<Set<bool*PredName>> =
//         match formula with
//         | Dis (f1, f2) ->
//             match validDisjunction already_seen_literals f1 with
//             | Continue already_seen_literals' ->
//                 validDisjunction already_seen_literals' f2
//             | Valid -> Valid
//         | Top -> Valid
//         | Bot -> Continue already_seen_literals
//         | Neg (Pred (pn, _)) ->
//             if Set.contains (true, pn) already_seen_literals
//             then Valid
//             else Continue (Set.add (false, pn) already_seen_literals)
//         | Pred (pn, _) -> cnf_formula
//             if Set.contains (false, pn) already_seen_literals
//             then Valid
//             else Continue (Set.add (true, pn) already_seen_literals)
//         | _ -> failwith "Should be either conjunction, literal or top/bot"
//     accumulateDisjunctions cnf_formula []
//     |> List.map (validDisjunction Set.empty)
//     |> List.fold (fun b cont_or_valid -> b && (match cont_or_valid with Valid -> true | _ -> False)) true

let validCNFFormula cnf_formula : bool =
    let rec disHelper pred_set cnf_formula =
        match cnf_formula with
        | Dis (f1, f2) -> 
            let (b, pred_set') = disHelper pred_set f1
            let (b', pred_set'') = disHelper pred_set' f2
            (b || b', pred_set'')
        | Neg (Pred (pred_name, terms)) -> (Set.contains (Pred (pred_name, terms)) pred_set, Set.add cnf_formula pred_set)
        | Pred _ -> (Set.contains (Neg cnf_formula) pred_set, Set.add cnf_formula pred_set)
        | Neg Bot | Top -> (true, pred_set)
        | Neg Top | Bot -> (false, pred_set)
        | _ -> failwithf "validCNFFormula only expects cnf formula"

    let rec conHelper cnf_formula = 
        match cnf_formula with
        | Con(f1, f2) -> conHelper f1 && conHelper f2
        | _ ->  fst (disHelper (Set.empty) cnf_formula)
    conHelper cnf_formula

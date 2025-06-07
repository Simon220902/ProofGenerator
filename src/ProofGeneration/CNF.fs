module CNF

open ProofSyntax
open ProofUtilityFunctions
open NewNameFunctions
open ProofMacros

type Literal =
  | Positive of PredName * Term list
  | Negative of PredName * Term list
  | Absurdity
  | Tautology

type Clause = Literal list

let negateLiteral lit = 
    match lit with
    | Positive (pn, terms) -> Negative (pn, terms)
    | Negative (pn, terms) -> Positive (pn, terms)
    | Absurdity -> Tautology
    | Tautology -> Absurdity
let clausify (formula: Formula) : Clause List =
    let rec getLiterals formula : Literal list = 
        match formula with
        | Dis (f1, f2) -> getLiterals f1 @ getLiterals f2
        | Pred (name, terms) -> [Positive (name, terms)]
        | Neg (Pred (name, terms)) -> [Negative (name, terms)]
        | Neg Top -> []
        | Bot -> []
        | Neg Bot -> [Tautology]
        | Top -> [Tautology]
        | _ -> failwithf "getLiterals only expects formulas which are disjunctions or literals but got %s" (ppFormula formula)

    let rec getClauses formula =
        match formula with
        | Con (f1, f2) -> getClauses f1 @ getClauses f2
        | _ -> [getLiterals formula]

    getClauses formula

let toIFF f : Formula * (Proof -> Proof) * (Proof -> Proof) = 
    let rec toIFFFormula formula = 
        match formula with
        | Top | Bot | Pred _ | Eq _-> formula
        | Neg f -> Neg (toIFFFormula f)
        | Con (f1, f2) -> Con (toIFFFormula f1, toIFFFormula f2)
        | Dis (f1, f2) -> Dis (toIFFFormula f1, toIFFFormula f2)
        | Imp (f1, f2) -> Dis (Neg (toIFFFormula f1), toIFFFormula f2)
        | _ -> failwith "Can only handle propositional fragment right now."
    
    let rec toIFFProof newAssumptionName formula impl_free_formula proof_of_formula : Proof =
        let toIFFProof, fromIFFProof = toIFFProof newAssumptionName, fromIFFProof newAssumptionName
        match (formula, impl_free_formula) with
        | _ when formula = impl_free_formula -> proof_of_formula
        | (Neg f, Neg impl_free_f) ->
            let NegI_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let l2 = Assumption NegI_assump
            let l3 = fromIFFProof impl_free_f f l2
            let l4 = NegE (l3, l1)
            NegI ((NegI_assump, impl_free_f), l4)
        | (Con (f1, f2), Con (impl_free_f1, impl_free_f2)) ->
            let proof_f1' = toIFFProof f1 impl_free_f1 (ConE1 proof_of_formula)
            let proof_f2' = toIFFProof f2 impl_free_f2 (ConE2 proof_of_formula)
            ConI (proof_f1', proof_f2')
        | (Dis (f1, f2), Dis (impl_free_f1, impl_free_f2)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let l2 = Assumption box1_assump
            let l3 = toIFFProof f1 impl_free_f1 l2
            let box1 = DisI1 (l3, impl_free_f2)
            let l4 = Assumption box2_assump
            let l5 = toIFFProof f2 impl_free_f2 l4
            let box2 = DisI2 (impl_free_f1, l5)
            DisE (l1, (box1_assump, box1), (box2_assump, box2))
            
        | (Imp (f1, f2), Dis (Neg impl_free_f1, impl_free_f2)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let l2 = LEM f1
            let l3 = Assumption box1_assump
            let l4 = ImpE (l1, l3) // f2
            let l5 = toIFFProof f2 impl_free_f2 l4
            let box1 = DisI2 (Neg impl_free_f1, l5)
            let l6 = Assumption box2_assump
            let l7 = toIFFProof (Neg f1) (Neg impl_free_f1) l6
            let box2 = DisI1 (l7, impl_free_f2)
            let l9 = DisE (l2, (box1_assump, box1), (box2_assump, box2))
            l9
        | (contains_imp, without_imp) -> failwithf "The formula containing implications is not equivelent to the formula without implications: %s≢%s" (ppFormula formula) (ppFormula impl_free_formula)
    
    and fromIFFProof newAssumptionName impl_free_formula formula proof_of_impl_free_formula : Proof =
        let toIFFProof, fromIFFProof = toIFFProof newAssumptionName, fromIFFProof newAssumptionName
        match (impl_free_formula, formula) with
        | _ when impl_free_formula = formula -> proof_of_impl_free_formula
        | (Dis (Neg (if1), if2), Imp (f1, f2)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let box1 =
                let neg_if1_proof = Assumption box1_assump
                let neg_f1_proof = fromIFFProof (Neg if1) (Neg f1) neg_if1_proof
                DisI1 (neg_f1_proof, f2)
            let box2 =
                let if2_proof = Assumption box2_assump
                let f2_proof = fromIFFProof if2 f2 if2_proof
                DisI2 (Neg f1, f2_proof)
            let neg_f1_dis_f2_proof =
                DisE (proof_of_impl_free_formula, (box1_assump, box1), (box2_assump, box2))
            let imp_assump = newAssumptionName ()
            let box3_assump = newAssumptionName ()
            let box4_assump = newAssumptionName ()
            let neg_f1_to_f1_impl_f2_proof =
                let neg_f1_proof = Assumption box3_assump
                let f1_proof = Assumption imp_assump
                let bot_proof = NegE (f1_proof, neg_f1_proof)
                let f2_proof = BotE (bot_proof, f2)
                ImpI ((imp_assump, f1), f2_proof)
            let f2_to_f1_impl_f2_proof =
                let f2_proof = Assumption box4_assump
                ImpI ((imp_assump, f1), f2_proof)
            DisE (neg_f1_dis_f2_proof, (box3_assump, neg_f1_to_f1_impl_f2_proof), (box4_assump, f2_to_f1_impl_f2_proof))
        | (Dis (if1, if2), Dis (f1, f2)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let if1_to_f1_dis_f2_proof =
                let f1_proof = fromIFFProof if1 f1 (Assumption box1_assump)
                DisI1 (f1_proof, f2)
            let if2_to_f1_dis_f2_proof =
                let f2_proof = fromIFFProof if2 f2 (Assumption box2_assump)
                DisI2 (f1, f2_proof)
            DisE (proof_of_impl_free_formula, (box1_assump, if1_to_f1_dis_f2_proof), (box2_assump, if2_to_f1_dis_f2_proof))
        | (Con (if1, if2), Con (f1, f2)) ->
            ConI ((fromIFFProof if1 f1 (ConE1 proof_of_impl_free_formula)), (fromIFFProof if2 f2 (ConE2 proof_of_impl_free_formula)))
        | (Neg if1, Neg f1) ->
            let NegI_assump = newAssumptionName ()
            let l1 = proof_of_impl_free_formula
            let l2 = Assumption NegI_assump
            let l3 = toIFFProof f1 if1 l2
            let l4 = NegE (l3, l1)
            NegI ((NegI_assump, f1), l4)
        | _ -> failwithf "fromImplFree gone bad impl_free_formula: %s, formula: %s" (ppFormula impl_free_formula) (ppFormula formula)

    let f_IF = toIFFFormula f
    let name_fun proof = makeAssumptionCreatorFun proof "Assumption_IFF"
    let toIFFProof proof = toIFFProof (name_fun [proof]) f f_IF proof
    let fromIFFProof proof = fromIFFProof (name_fun [proof]) f_IF f proof

    f_IF, toIFFProof , fromIFFProof 

let toNNF f : Formula * (Proof -> Proof) * (Proof -> Proof) =
    let rec toNNFFormula formula =
        match formula with
        | Neg Top | Neg Bot | Top | Bot | Pred (_, _)
        | Eq _ | Neg (Eq _)
        | Neg (Pred (_, _)) -> formula
        | Neg (Neg f) -> toNNFFormula f
        | Con (f1, f2) -> Con (toNNFFormula f1, toNNFFormula f2)
        | Dis (f1, f2) -> Dis (toNNFFormula f1, toNNFFormula f2)
        | Neg (Con (f1, f2)) -> Dis (toNNFFormula (Neg f1), toNNFFormula (Neg f2))
        | Neg (Dis (f1, f2)) -> Con (toNNFFormula (Neg f1), toNNFFormula (Neg f2))
        | _ -> failwithf "NNF expects formula to consist only of propositional connectives and be implication free: %s" (ppFormula formula)
    
    let rec toNNFProof newAssumptionName formula nnf_formula proof_of_formula =
        let toNNFProof = toNNFProof newAssumptionName
        match (formula, nnf_formula) with
        | _ when formula = nnf_formula -> proof_of_formula
        | (Neg (Neg f), f_nnf) ->
            let proof_of_f = DblNegE f proof_of_formula
            toNNFProof f f_nnf proof_of_f

        | (Con (f1, f2), Con (f1_nnf, f2_nnf)) -> 
            let proof1 = toNNFProof f1 f1_nnf (ConE1 proof_of_formula)
            let proof2 = toNNFProof f2 f2_nnf (ConE2 proof_of_formula)
            ConI (proof1, proof2)
        | (Dis (f1, f2), Dis (f1_nnf, f2_nnf)) -> 
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let l2 = Assumption box1_assump
            let l3 = toNNFProof f1 f1_nnf l2
            let l4 = DisI1 (l3, f2_nnf)
            let l5 = Assumption box2_assump
            let l6 = toNNFProof f2 f2_nnf l5
            let l7 = DisI2 (f1_nnf, l6)
            let l8 = DisE (l1, (box1_assump, l4), (box2_assump, l7))
            l8
        | (Neg (Con (f1, f2)), Dis (neg_f1_nnf, neg_f2_nnf)) -> 
            let l1 = DeMorgansLawNegConForward f1 f2 proof_of_formula
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l2 = Assumption box1_assump
            let l3 = toNNFProof (Neg f1) neg_f1_nnf l2
            let box1 = DisI1 (l3, neg_f2_nnf)
            let l4 = Assumption box2_assump
            let l5 = toNNFProof (Neg f2) neg_f2_nnf l4
            let box2 = DisI2 (neg_f1_nnf, l5)
            DisE (l1, (box1_assump, box1), (box2_assump, box2))
            
        | (Neg (Dis (f1, f2)), Con (neg_f1_nnf, neg_f2_nnf)) ->
            let neg_f1_con_neg_f2_proof = DeMorgansLawNegDisForward f1 f2 proof_of_formula
            let neg_f1_to_NNF_proof =
                toNNFProof (Neg f1) neg_f1_nnf (ConE1 neg_f1_con_neg_f2_proof)
            let neg_f2_to_NNF_proof =
                toNNFProof (Neg f2) neg_f2_nnf (ConE2 neg_f1_con_neg_f2_proof)
            ConI (neg_f1_to_NNF_proof, neg_f2_to_NNF_proof)
        | _ -> failwithf "NNF expects formula to consist only of propositional connectives and be implication free: %s" (ppFormula formula)

    let rec fromNNFProof newAssumptionName nnf_formula formula proof_of_NNF_formula =
        let fromNNFProof = fromNNFProof newAssumptionName
        match (nnf_formula, formula) with
        | _ when formula = nnf_formula -> proof_of_NNF_formula
        | (f_nnf, Neg (Neg f)) ->
            let proof_of_f = fromNNFProof f_nnf f proof_of_NNF_formula
            DblNegI f proof_of_f
        | (Con (f1_nnf, f2_nnf), Con (f1, f2)) ->
            let proof1 = fromNNFProof f1_nnf f1 (ConE1 proof_of_NNF_formula)
            let proof2 = fromNNFProof f2_nnf f2 (ConE2 proof_of_NNF_formula)
            ConI (proof1, proof2)
        | (Dis (f1_nnf, f2_nnf), Dis (f1, f2)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_NNF_formula
            let l2 = Assumption box1_assump
            let l3 = fromNNFProof f1_nnf f1 l2
            let l4 = DisI1 (l3, f2)
            let l5 = Assumption box2_assump
            let l6 = fromNNFProof f2_nnf f2 l5
            let l7 = DisI2 (f1, l6)
            let l8 = DisE (l1, (box1_assump, l4), (box2_assump, l7))
            l8
        | (Dis (neg_f1_nnf, neg_f2_nnf), Neg (Con (f1, f2))) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let box1 =
                let neg_f1_proof = fromNNFProof neg_f1_nnf (Neg f1) (Assumption box1_assump)
                DisI1 (neg_f1_proof, Neg f2)
            let box2 =
                let neg_f2_proof = fromNNFProof neg_f2_nnf (Neg f2) (Assumption box2_assump)
                DisI2 (Neg f1, neg_f2_proof)
            let neg_f1_dis_neg_f2_proof = DisE (proof_of_NNF_formula, (box1_assump, box1), (box2_assump, box2))
            DeMorgansLawNegConBackward f1 f2 neg_f1_dis_neg_f2_proof

        | (Con (neg_f1_nnf, neg_f2_nnf), Neg (Dis (f1, f2))) ->
            let neg_f1_proof = fromNNFProof neg_f1_nnf (Neg f1) (ConE1 proof_of_NNF_formula)
            let neg_f2_proof = fromNNFProof neg_f2_nnf (Neg f2) (ConE2 proof_of_NNF_formula)
            let neg_f1_con_neg_f2_proof = ConI (neg_f1_proof, neg_f2_proof)
            DeMorgansLawNegDisBackward f1 f2 neg_f1_con_neg_f2_proof
            
        | _ -> failwithf "NNF expects formula to consist only of propositional connectives and be implication free: %s" (ppFormula formula)
    
    let name_fun proof = makeAssumptionCreatorFun proof "Assumption_NNF"
    let f_IF, toIFProof, fromIFProof = toIFF f
    let f_NNF = toNNFFormula f_IF

    let toNNFProof  proof  = toNNFProof (name_fun [proof]) f_IF f_NNF (toIFProof proof)
    let fromNNFProof proof = fromIFProof (fromNNFProof (name_fun [proof]) f_NNF f_IF proof)

    f_NNF, toNNFProof, fromNNFProof

let toCNF f  : Formula * (Proof -> Proof) * (Proof -> Proof) =
    let rec toDISTR f1 f2 =
        match (f1, f2) with
        | (Con (f11, f12), _) -> Con (toDISTR f11 f2, toDISTR f12 f2)
        | (_, Con (f21, f22)) -> Con (toDISTR f1 f21, toDISTR f1 f22)
        | (_, _) -> Dis (f1, f2)
        
    let rec toCNFFormula formula =
        match formula with
        | Neg Top | Neg Bot | Top | Bot | Pred (_, _)
        | Eq _ | Neg (Eq _)
        | Neg (Pred (_, _)) -> formula
        | Con (f1, f2) -> Con (toCNFFormula f1, toCNFFormula f2)
        | Dis (f1, f2) -> toDISTR (toCNFFormula f1) (toCNFFormula f2)
        | _ -> failwithf "We expect formula given to CNF to only consists of propositional connectives and on NNF: %s" (ppFormula formula)

    let rec toDISTRProof newAssumptionName formula distr_formula proof_of_formula =
        let toDISTRProof = toDISTRProof newAssumptionName
        match (formula, distr_formula) with
        | _ when formula = distr_formula -> proof_of_formula
        | (Dis ((Con (f11, f12)), f2), Con (distr_f11_f2, distr_f12_f2)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let box1 =
                let l2 = Assumption box1_assump
                let l3 = ConE1 l2
                let l4 = DisI1 (l3, f2)
                let l5 = toDISTRProof (Dis (f11, f2)) distr_f11_f2 l4
                let l6 = ConE2 l2
                let l7 = DisI1 (l6, f2)
                let l8 = toDISTRProof (Dis (f12, f2)) distr_f12_f2 l7
                ConI (l5, l8)
            let box2 =
                let l9 = Assumption box2_assump
                let l10 = DisI2 (f11, l9)
                let l11 = toDISTRProof (Dis (f11, f2)) distr_f11_f2 l10
                let l12 = DisI2 (f12, l9)
                let l13 = toDISTRProof (Dis (f12, f2)) distr_f12_f2 l12
                ConI (l11, l13)
            DisE (l1, (box1_assump, box1), (box2_assump, box2))
        | (Dis (f1, (Con (f21, f22))), Con (distr_f1_f21, distr_f1_f22)) ->
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let box1 =
                let l2 = Assumption box1_assump 
                let l3 = DisI1 (l2, f21)
                let l4 = toDISTRProof (Dis (f1, f21)) distr_f1_f21 l3 
                let l5 = DisI1 (l2, f22) 
                let l6 = toDISTRProof (Dis (f1, f22)) distr_f1_f22 l5 
                ConI (l4, l6)
            let box2 =
                let l7 = Assumption box2_assump //Con (f21, f22)
                let l8 = ConE1 l7
                let l9 = DisI2 (f1, l8)
                let l10 = toDISTRProof (Dis (f1, f21)) distr_f1_f21 l9
                let l11 = ConE2 l7
                let l12 = DisI2 (f1, l11)
                let l13 = toDISTRProof (Dis (f1, f22)) distr_f1_f22 l12
                ConI (l10, l13)
            DisE (l1, (box1_assump, box1), (box2_assump, box2))
        | _ -> failwithf "toDISTR only expects propositional connectives or formulas on CNF! %s | distr_formula %s" (ppFormula formula) (ppFormula distr_formula)

    let rec toCNFProof newAssumptionName formula cnf_formula proof_of_formula =
        let toCNFProof = toCNFProof newAssumptionName
        match (formula, cnf_formula) with
        | _ when formula = cnf_formula -> proof_of_formula
        | (Con (f1, f2), Con (cnf1, cnf2)) ->
            let proof_cnf1 = toCNFProof f1 cnf1 (ConE1 proof_of_formula)
            let proof_cnf2 = toCNFProof f2 cnf2 (ConE2 proof_of_formula)
            ConI (proof_cnf1, proof_cnf2)
        | (Dis (f1, f2), Con (_, _)) ->
            let cnf1 = toCNFFormula f1
            let cnf2 = toCNFFormula f2
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = proof_of_formula
            let box1 =
                let l2 = Assumption box1_assump
                let l3 = toCNFProof f1 cnf1 l2
                DisI1 (l3, cnf2)
            let box2 =
                let l4 = Assumption box2_assump
                let l5 = toCNFProof f2 cnf2 l4
                DisI2 (cnf1, l5)
            let cnf1_dis_cnf2 = DisE (l1, (box1_assump, box1), (box2_assump, box2))
            toDISTRProof newAssumptionName (Dis (cnf1, cnf2)) cnf_formula cnf1_dis_cnf2
        | _ -> failwithf "CNF only expects propositional connectives or formulas on NNF! %s to %s" (ppFormula formula) (ppFormula cnf_formula)

    let rec fromDISTRProof newAssumptionName distr_formula formula proof_of_distr_formula =
        let fromDISTRProof = fromDISTRProof newAssumptionName
        match (distr_formula, formula) with
        | _ when formula = distr_formula -> proof_of_distr_formula
        | (Con (distr_f11_f2, distr_f12_f2), Dis ((Con (f11, f12)), f2)) ->
            let l1 = proof_of_distr_formula
            let l2 = fromDISTRProof distr_f11_f2 (Dis (f11, f2)) (ConE1 proof_of_distr_formula)
            let l3 = fromDISTRProof distr_f12_f2 (Dis (f12, f2)) (ConE2 proof_of_distr_formula)
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let box3_assump = newAssumptionName ()
            let box4_assump = newAssumptionName ()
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
            let l2 = fromDISTRProof distr_f1_f21 (Dis (f1, f21)) (ConE1 proof_of_distr_formula)
            let l3 = fromDISTRProof distr_f1_f22 (Dis (f1, f22)) (ConE2 proof_of_distr_formula)
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let box3_assump = newAssumptionName ()
            let box4_assump = newAssumptionName ()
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

    let rec fromCNFProof newAssumptionName cnf_formula formula proof_of_CNF_formula =
        let fromCNFProof = fromCNFProof newAssumptionName
        match (cnf_formula, formula) with
        | _ when cnf_formula = formula -> proof_of_CNF_formula
        | (Con (cnf1, cnf2), Con (f1, f2)) ->
            let proof_f1 = fromCNFProof cnf1 f1 (ConE1 proof_of_CNF_formula)
            let proof_f2 = fromCNFProof cnf2 f2 (ConE2 proof_of_CNF_formula)
            ConI (proof_f1, proof_f2)
        | (Con (distr_cnf1, distr_cnf2), Dis (f1, f2)) ->
            let cnf1 = toCNFFormula f1
            let cnf2 = toCNFFormula f2
            let cnf1_dis_cnf2 = fromDISTRProof newAssumptionName cnf_formula (Dis (cnf1, cnf2)) proof_of_CNF_formula
            let box1_assump = newAssumptionName ()
            let box2_assump = newAssumptionName ()
            let l1 = cnf1_dis_cnf2
            let box1 =
                let l2 = Assumption box1_assump
                let l3 = fromCNFProof cnf1 f1 l2
                DisI1 (l3, f2)
            let box2 =
                let l4 = Assumption box2_assump
                let l5 = fromCNFProof cnf2 f2 l4
                DisI2 (f1, l5) 
            DisE (l1, (box1_assump, box1), (box2_assump, box2))
        | _ -> failwithf "fromCNF only expects propositional connectives or formulas already on CNF! CNF formula %s | target formula %s" (ppFormula cnf_formula) (ppFormula formula)

    let name_fun proof = makeAssumptionCreatorFun proof "Assumption_CNF"
    let f_NNF, toNNFProof, fromNNFProof = toNNF f
    let f_CNF = toCNFFormula f_NNF

    let toCNFProof  proof  = toCNFProof (name_fun [proof]) f_NNF f_CNF (toNNFProof proof)
    let fromCNFProof proof = fromNNFProof (fromCNFProof (name_fun [proof]) f_CNF f_NNF proof)

    f_CNF, toCNFProof, fromCNFProof
let CNFFormulaEquivalence formula : Formula * (ProofSchema * ProofSchema) =
    let cnf_formula, toCNFProof, fromCNFProof = toCNF formula
    let pred_fun_arities = extractPredFunArities formula
    let parameters = Map.empty
    let premise = Assumption "Premise"

    (cnf_formula, 
    ((pred_fun_arities, parameters, Map.ofList [("Premise", formula)], cnf_formula, toCNFProof premise), 
    (pred_fun_arities, parameters, Map.ofList [("Premise", cnf_formula)], formula, fromCNFProof premise)))

type PredSetOrPred = PredSet' of Set<Formula> | Pred' of PredName | Top' | NegBot'

let validFormulaUsingCNF f : Option<Map<PredName, bool>> =
    let f_cnf, _, _ = toCNF f
    let clauses = clausify f_cnf
    let rec validClause (clause: Clause) : bool =
        match clause with
        | [] -> false
        | literal1::rst ->
            if literal1 = Tautology then true
            elif List.fold (fun acc literal2 -> if acc then acc else literal1 = negateLiteral literal2) false rst then true
            else validClause rst
    let rec tryFindInvalidClause (clauses : List<Clause>) : Option<Map<PredName, bool>> = 
        match clauses with
        | [] -> None
        | clause::rst -> 
            if validClause clause then tryFindInvalidClause rst
            else 
                List.map (fun literal ->
                    match literal with 
                    | Positive (pn, terms) -> (pn, false)
                    | Negative (pn, terms) -> (pn, true)
                    | Tautology -> failwith "An invalid clause cannot contain Top"
                    | Absurdity -> failwithf "Absurdity should be filtered out"
                ) (List.filter (fun literal -> literal <> Absurdity) clause)
                |> Map.ofList |> Some
    tryFindInvalidClause clauses
    |>  Option.map (fun counter ->
            Set.fold (fun counter pred_name ->
                match Map.tryFind pred_name counter with
                | Some _ -> counter
                | None -> Map.add pred_name false counter
            ) counter (ProofUtilityFunctions.getPreds f)
        )

let constructProofCNF (proof_refs : Map<Formula, Proof>) (succedent : Formula) : Proof option =
    let proveTautology f : Option<Proof> =
        let rec disHelperFormula pred_set cnf_formula =
            match cnf_formula with
            | Dis (f1, f2) -> 
                let (b, pred_set') = disHelperFormula pred_set f1
                let (b', pred_set'') = disHelperFormula pred_set' f2
                (b || b', pred_set'')
            | Neg (Pred (pred_name, terms)) -> Set.contains (Pred (pred_name, terms)) pred_set, Set.add cnf_formula pred_set
            | Pred _ -> (Set.contains (Neg cnf_formula) pred_set, Set.add cnf_formula pred_set)
            | Neg Bot | Top -> (true, pred_set)
            | Neg Top | Bot -> (false, pred_set)
            | _ -> failwithf "validCNFFormula only expects cnf formula"

        let rec conHelperFormula cnf_formula = 
            match cnf_formula with
            | Con(f1, f2) -> conHelperFormula f1 && conHelperFormula f2
            | _ ->  fst (disHelperFormula (Set.empty) cnf_formula)

        let rec disHelperProofOpt dis_formula literal literal_proof = // Literal is either a predicate or negation of a predicate
            match dis_formula with
            | Dis (A, B) ->
                match disHelperProofOpt A literal literal_proof with
                | Some proofA -> Some (DisI1 (proofA, B))
                | None ->
                    match disHelperProofOpt B literal literal_proof with
                    | Some proofB -> Some (DisI2 (A, proofB))
                    | None -> None
            | l when literal = l -> Some literal_proof
            | l -> None
        
        let rec findPredForLem pred_set dis_formula : PredSetOrPred =
            match dis_formula with
            | Dis (A, B) ->
                match findPredForLem pred_set A with
                | PredSet' ps -> findPredForLem ps B
                | x -> x
            | Pred (pn, []) when Set.contains (Neg (Pred (pn, []))) pred_set -> Pred' pn
            | Neg (Pred (pn, [])) when Set.contains (Pred (pn, [])) pred_set -> Pred' pn
            | Pred (_, [])
            | Neg (Pred (_, [])) -> PredSet' (Set.add dis_formula pred_set)
            | Top -> Top'
            | Neg Bot -> NegBot'
            | Bot | Neg Top -> PredSet' pred_set
            | _ -> failwithf "DisFormula should only contain disjunctions or literals: %s" (ppFormula dis_formula)     

        let makeDisProofProof dis_formula =
            let dis_proof_opt =
                match findPredForLem Set.empty dis_formula with
                | PredSet' _ -> failwith "Every disjunction needs either a LEM, Top or ~ Bot."
                | Pred' pn ->
                    let predicate = Pred (pn, [])
                    let neg_predicate = Neg (Pred (pn, []))
                    let pred_assump = "pred_assump"
                    let neg_pred_assump = "neg_pred_assump"
                    let dis_proof_pred = disHelperProofOpt dis_formula predicate (Assumption pred_assump)
                    let dis_proof_neg_pred = disHelperProofOpt dis_formula neg_predicate (Assumption neg_pred_assump)
                    let lem = LEM predicate
                    Option.map2 (fun x y -> DisE (lem, (pred_assump, x), (neg_pred_assump, y))) dis_proof_pred dis_proof_neg_pred
                | Top' ->
                    disHelperProofOpt dis_formula Top TopI
                | NegBot' ->
                    disHelperProofOpt dis_formula (Neg Bot) (NegI (("bot", Bot), Assumption "bot"))
            match dis_proof_opt with
            | Some proof -> proof
            | None -> failwithf "Failed to find proof of dis_formula: %s" (ppFormula dis_formula)

        let rec conHelperProof cnf_formula =
            match cnf_formula with
            | Con (f1, f2) -> ConI (conHelperProof f1, conHelperProof f2)
            | Top -> TopI
            | Neg Bot -> NegI (("bot", Bot), Assumption "bot")
            | Dis _ -> makeDisProofProof cnf_formula 
            | _ -> failwith "validCNFFormulaProof only expects formula which are CNF."
        
        let f_cnf, _, fromCNF = toCNF f
        let valididy = conHelperFormula f_cnf
        if valididy then Some (conHelperProof f_cnf |> fromCNF)
        else None
    let proveConjuntionOfProofRefs (proof_refs : Map<Formula, Proof>) : Proof option = 
        let rec leftSide (proof_refs : (Formula * Proof) List) : Proof option = 
            match proof_refs with
            | [] -> None
            | (_, proof1)::rst -> 
                match leftSide rst with
                | Some proof2 -> Some (ConI (proof1, proof2))
                | None -> Some proof1
        proof_refs
        |> Map.toList
        |> leftSide

    let rec leftSide (antecedents : Formula List) : Formula option = 
        match antecedents with
        | [] -> None
        | f1::rst -> 
            match leftSide rst with
            | Some f2 -> Some (Con(f1, f2))
            | None -> Some f1
    let implication =
        match leftSide (proof_refs |> Map.toList |> List.map fst) with
        | Some left_side -> Imp (left_side, succedent)
        | None -> succedent

    let proof_opt = proveTautology implication
    match proof_opt with
    | Some proof_of_imp ->
        let con_proof_opt = proveConjuntionOfProofRefs proof_refs
        match con_proof_opt with
        | Some proof_of_con -> Some (ImpE (proof_of_imp, proof_of_con))
        | None -> Some proof_of_imp
    | None -> None

// let proveSequentCNF antecedents succedent : ProofSchema option = 
//     let antecedents_list = List.mapi (fun i antecedent -> sprintf "premise_%i" i, antecedent) antecedents
//     let proof_refs = antecedents_list |> List.map (fun (name, f) -> f, Assumption name) |> Map.ofList
//     match constructProofCNF proof_refs succedent with
//     | Some proof ->
//         let antecedents_map = antecedents_list |> Map.ofList
//         let pred_fun_arities =
//             let pred_fun_arities = extractPredFunArities succedent
//             List.fold (fun pred_fun_arities formula ->
//                 let pred_fun_arities' = extractPredFunArities formula
//                 Map.fold (fun pred_fun_arities name (pred_or_fun, arity) ->
//                     match Map.tryFind name pred_fun_arities with
//                     | Some (pred_or_fun', arity') -> 
//                         if (pred_or_fun', arity') = (pred_or_fun, arity) then pred_fun_arities
//                         else failwith "Inconsistent pred fun use in given antecedents and succedent."
//                     | None -> Map.add name (pred_or_fun, arity) pred_fun_arities
//                 ) pred_fun_arities pred_fun_arities'
//             ) pred_fun_arities antecedents
        
//         Some (pred_fun_arities, Map.empty, antecedents_map, succedent, proof)
//     | None -> None
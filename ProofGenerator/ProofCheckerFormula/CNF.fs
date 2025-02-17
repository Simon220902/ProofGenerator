module CNF

open ProofSyntax

// Phi -||- Psi, where Psi is in CNF.
// Psi = CNF(NNF(IMPL_FREE(Phi)))

// IMPL_FREE(Phi) Phi |- Impl_free(Phi)
let impl_free formula proof_of_formula : Proof =
    let rec impl_free_formula formula = 
        match formula with
        | Top | Bot | Pred _ -> formula
        | Neg f -> Neg (impl_free_formula f)
        | Con (f1, f2) -> Con (impl_free_formula f1, impl_free_formula f2)
        | Dis (f1, f2) -> Dis (impl_free_formula f1, impl_free_formula f2)
        | Imp (f1, f2) -> Dis (Neg (impl_free_formula f1), impl_free_formula f2)
        | _ -> failwith "Can only handle propositional fragment right now."
    
    let rec impl_free_to_impl impl_free_formula formula proof_of_impl_free_formula : Proof =
        match (impl_free_formula, formula) with
        | _ when impl_free_formula = formula -> proof_of_impl_free_formula
        | (Dis (Neg (if1), if2), Imp (f1, f2)) ->
            (*
                THIS IS A BIT FUCKERY
                ~if1 \/ if2 |- f1 -> f2
                ~if1 \/ if2      by proof_of_impl_free_formula
                neg_if1_to_neg_f1_dis_f2_proof
                    ~if1             assumption
                    ~f1              by impl_free_to_impl(~if1, ~f1, ...)
                    ~f1  \/ f2       by dis_i1
                f2_to_neg_f1_dis_f2_proof
                    if2              asssumption
                    f2               by impl_free_to_impl(if2, f2, ...)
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
            let neg_if1_to_neg_f1_dis_f2_proof =
                let neg_if1_proof = Assumption "neg_if1"
                let neg_f1_proof = impl_free_to_impl (Neg if1) (Neg f1) neg_if1_proof
                DisI1 (neg_f1_proof, f2)
            let f2_to_neg_f1_dis_f2_proof =
                let if2_proof = Assumption "if2"
                let f2_proof = impl_free_to_impl if2 f2 if2_proof
                DisI2 (Neg f1, f2_proof)
            let neg_f1_dis_f2_proof =
                DisE (proof_of_impl_free_formula, ("neg_if1", neg_if1_to_neg_f1_dis_f2_proof), ("if2", f2_to_neg_f1_dis_f2_proof))
            let neg_f1_to_f1_impl_f2_proof =
                let neg_f1_proof = Assumption "neg_f1"
                let f1_proof = Assumption "f1"
                let bot_proof = NegE (f1_proof, neg_f1_proof)
                let f2_proof = BotE (bot_proof, f2)
                ImpI (("f1", f1), f2_proof)
            let f2_to_f1_impl_f2_proof =
                let f2_proof = Assumption "f2"
                ImpI (("f1", f1), f2_proof)
            DisE (neg_f1_dis_f2_proof, ("neg_f1", neg_f1_to_f1_impl_f2_proof), ("f2", f2_to_f1_impl_f2_proof))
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
            let if1_to_f1_dis_f2_proof =
                let f1_proof = impl_free_to_impl if1 f1 (Assumption "if1")
                DisI1 (f1_proof, f2)
            let if2_to_f1_dis_f2_proof =
                let f2_proof = impl_free_to_impl if2 f2 (Assumption "if2")
                DisI2 (f1, f2_proof)
            DisE (proof_of_impl_free_formula, ("if1", if1_to_f1_dis_f2_proof), ("if2", if2_to_f1_dis_f2_proof))
        | (Con (if1, if2), Con (f1, f2)) ->
            ConI ((impl_free_to_impl if1 f1 (Assumption "if1")), (impl_free_to_impl if2 f2 (Assumption "if2")))
        | (Neg if1, Neg f1) ->
            let l1 = proof_of_impl_free_formula
            let l2 = Assumption "neg_neg_phi"
            let l3 = DblNegE f1 l2
            let l4 = impl_to_impl_free f1 if1 l3
            let l5 = NegE (l4, l1)
            let l6 = PBC (("neg_neg_phi", Neg (Neg f1)), l5)
            l6
       
        | _ -> failwithf "Impl_free_to_impl gone bad impl_free_formula: %s, formula: %s" (ppFormula impl_free_formula) (ppFormula formula)



    and impl_to_impl_free formula impl_free_formula proof_of_formula : Proof =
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
            let l1 = proof_of_formula
            let l2 = Assumption "neg_neg_impl_free_phi"
            let l3 = DblNegE impl_free_f l2
            let l4 = impl_free_to_impl impl_free_f f l3
            let l5 = NegE (l4, l1)
            let l6 = PBC (("neg_neg_impl_free_phi", Neg (Neg impl_free_f)), l5)
            l6
        | (Con (f1, f2), Con (impl_free_f1, impl_free_f2)) ->
            let proof_f1' = impl_free_to_impl f1 impl_free_f1 (ConE1 proof_of_formula)
            let proof_f2' = impl_free_to_impl f2 impl_free_f2 (ConE2 proof_of_formula)
            ConI (proof_f1', proof_f2')
        | (Dis (f1, f2), Dis (impl_free_f1, impl_free_f2)) ->
            printfn "%s not equal %s" (ppFormula formula) (ppFormula impl_free_formula)
            let l1 = proof_of_formula
            let l2 = Assumption "assump_f1"
            let l3 = impl_to_impl_free f1 impl_free_f1 l2
            let l4 = DisI1 (l3, impl_free_f2)
            let l5 = Assumption "assump_f2"
            let l6 = impl_to_impl_free f2 impl_free_f2 l5
            let l7 = DisI2 (impl_free_f1, l6)
            let l8 = DisE (l1, ("assump_f1", l4), ("assump_f2", l6))
            l8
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
            let l1 = proof_of_formula
            let l2 = LEM f1
            let l3 = Assumption "imp_to_impl_free1"
            let l4 = ImpE (l1, l3) // f2
            let l5 = impl_to_impl_free f2 impl_free_f2 l4
            let l6 = DisI2 (Neg impl_free_f1, l5)
            let l7 = Assumption "imp_to_impl_free2"
            let l8 = DisI1 (l7, impl_free_f2)
            let l9 = DisE (l2, ("imp_to_impl_free1", l6), ("imp_to_impl_free2", l8))
            l9
        | (contains_imp, without_imp) -> failwithf "The formula containing implications is not equivelent to the formula without implications: %s≢%s" (ppFormula formula) (ppFormula impl_free_formula)

    impl_to_impl_free formula (impl_free_formula formula) proof_of_formula
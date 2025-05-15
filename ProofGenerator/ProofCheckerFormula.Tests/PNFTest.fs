namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open PNF
open ProofChecker
open BoxProofSyntax
open ProofNormalization
open System.Threading

[<TestFixture>]
type TestRenaming () =
    let P = Pred ("P", [Var "x"])
    let Q = Pred ("Q", [Var "x"])
    let AllP = All ("x", P)
    let AllQ = All ("x", Q)
    let ExiP = Exi ("x", P)
    let ExiQ = Exi ("x", Q)
    let formulas = 
        [Neg AllP; Imp (AllP, AllQ); Con (AllP, AllQ); Dis (AllP, AllQ);
         Neg ExiP; Imp (ExiP, ExiQ); Con (ExiP, ExiQ); Dis (ExiP, ExiQ);
         Imp (AllP, ExiQ); Con (AllP, ExiQ); Dis (AllP, ExiQ);
         Imp (ExiP, AllQ); Con (ExiP, AllQ); Dis (ExiP, AllQ);
         Neg (Neg AllP); Neg (Imp (AllP, AllQ)); Neg (Con (AllP, AllQ)); Neg (Dis (AllP, AllQ));
         Neg (Neg ExiP); Neg (Imp (ExiP, ExiQ)); Neg (Con (ExiP, ExiQ)); Neg (Dis (ExiP, ExiQ));
         Neg (Imp (AllP, ExiQ)); Neg (Con (AllP, ExiQ)); Neg (Dis (AllP, ExiQ));
         Neg (Imp (ExiP, AllQ)); Neg (Con (ExiP, AllQ)); Neg (Dis (ExiP, AllQ));
         Imp (Neg AllP, AllQ); Con (Neg AllP, AllQ); Dis (Neg AllP, AllQ);
         Imp (Neg ExiP, ExiQ); Con (Neg ExiP, ExiQ); Dis (Neg ExiP, ExiQ);
         Imp (Neg AllP, ExiQ); Con (Neg AllP, ExiQ); Dis (Neg AllP, ExiQ);
         Imp (Neg ExiP, AllQ); Con (Neg ExiP, AllQ); Dis (Neg ExiP, AllQ);
         Imp (AllP, Neg AllQ); Con (AllP, Neg AllQ); Dis (AllP, Neg AllQ);
         Imp (ExiP, Neg ExiQ); Con (ExiP, Neg ExiQ); Dis (ExiP, Neg ExiQ);
         Imp (AllP, Neg ExiQ); Con (AllP, Neg ExiQ); Dis (AllP, Neg ExiQ);
         Imp (ExiP, Neg AllQ); Con (ExiP, Neg AllQ); Dis (ExiP, Neg AllQ);
         Imp (Neg AllP, Neg AllQ); Con (Neg AllP, Neg AllQ); Dis (Neg AllP, Neg AllQ);
         Imp (Neg ExiP, Neg ExiQ); Con (Neg ExiP, Neg ExiQ); Dis (Neg ExiP, Neg ExiQ);
         Imp (Neg AllP, Neg ExiQ); Con (Neg AllP, Neg ExiQ); Dis (Neg AllP, Neg ExiQ);
         Imp (Neg ExiP, Neg AllQ); Con (Neg ExiP, Neg AllQ); Dis (Neg ExiP, Neg AllQ);
         Imp (Con(AllP, ExiQ), P); Imp (Dis(AllP, ExiQ), P); Imp (Imp(AllP, ExiQ), P);
         Imp (Q, Con(AllP, ExiQ)); Imp (Q, Dis(AllP, ExiQ)); Imp (Q, Imp(AllP, ExiQ));
         Con (Con(AllP, ExiQ), P); Con (Dis(AllP, ExiQ), P); Con (Imp(AllP, ExiQ), P);
         Con (Q, Con(AllP, ExiQ)); Con (Q, Dis(AllP, ExiQ)); Con (Q, Imp(AllP, ExiQ));
         Dis (Con(AllP, ExiQ), P); Dis (Dis(AllP, ExiQ), P); Dis (Imp(AllP, ExiQ), P);
         Dis (Q, Con(AllP, ExiQ)); Dis (Q, Dis(AllP, ExiQ)); Dis (Q, Imp(AllP, ExiQ))]    

    static member TestCases =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCases")>]
    member this.TestCNFEquiv (i) = 
        let formula = formulas[i]
        let actual_suc = renameQuantifiers formula
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let antecedents_from = Map.ofList ["Premise", actual_suc]
        let proof_to_renaming = renameQuantifiersProof formula actual_suc (Assumption "Premise")
        let proof_from_renaming = renameQuantifiersProof actual_suc formula (Assumption "Premise")
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, actual_suc, proof_to_renaming)
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

[<TestFixture>]
type TestPNF () =
    let P = Pred ("P", [Var "x"])
    let Q = Pred ("Q", [Var "x"])
    let AllP = All ("x", P)
    let AllQ = All ("x", Q)
    let ExiP = Exi ("x", P)
    let ExiQ = Exi ("x", Q)
    let formulas = 
        [Neg AllP; Imp (AllP, AllQ); Con (AllP, AllQ); Dis (AllP, AllQ);
         Neg ExiP; Imp (ExiP, ExiQ); Con (ExiP, ExiQ); Dis (ExiP, ExiQ);
         Imp (AllP, ExiQ); Con (AllP, ExiQ); Dis (AllP, ExiQ);
         Imp (ExiP, AllQ); Con (ExiP, AllQ); Dis (ExiP, AllQ);
         Neg (Neg AllP); Neg (Imp (AllP, AllQ)); Neg (Con (AllP, AllQ)); Neg (Dis (AllP, AllQ));
         Neg (Neg ExiP); Neg (Imp (ExiP, ExiQ)); Neg (Con (ExiP, ExiQ)); Neg (Dis (ExiP, ExiQ));
         Neg (Imp (AllP, ExiQ)); Neg (Con (AllP, ExiQ)); Neg (Dis (AllP, ExiQ));
         Neg (Imp (ExiP, AllQ)); Neg (Con (ExiP, AllQ)); Neg (Dis (ExiP, AllQ));
         Imp (Neg AllP, AllQ); Con (Neg AllP, AllQ); Dis (Neg AllP, AllQ);
         Imp (Neg ExiP, ExiQ); Con (Neg ExiP, ExiQ); Dis (Neg ExiP, ExiQ);
         Imp (Neg AllP, ExiQ); Con (Neg AllP, ExiQ); Dis (Neg AllP, ExiQ);
         Imp (Neg ExiP, AllQ); Con (Neg ExiP, AllQ); Dis (Neg ExiP, AllQ);
         Imp (AllP, Neg AllQ); Con (AllP, Neg AllQ); Dis (AllP, Neg AllQ);
         Imp (ExiP, Neg ExiQ); Con (ExiP, Neg ExiQ); Dis (ExiP, Neg ExiQ);
         Imp (AllP, Neg ExiQ); Con (AllP, Neg ExiQ); Dis (AllP, Neg ExiQ);
         Imp (ExiP, Neg AllQ); Con (ExiP, Neg AllQ); Dis (ExiP, Neg AllQ);
         Imp (Neg AllP, Neg AllQ); Con (Neg AllP, Neg AllQ); Dis (Neg AllP, Neg AllQ);
         Imp (Neg ExiP, Neg ExiQ); Con (Neg ExiP, Neg ExiQ); Dis (Neg ExiP, Neg ExiQ);
         Imp (Neg AllP, Neg ExiQ); Con (Neg AllP, Neg ExiQ); Dis (Neg AllP, Neg ExiQ);
         Imp (Neg ExiP, Neg AllQ); Con (Neg ExiP, Neg AllQ); Dis (Neg ExiP, Neg AllQ);
         Imp (Con(AllP, ExiQ), P); Imp (Dis(AllP, ExiQ), P); Imp (Imp(AllP, ExiQ), P);
         Imp (Q, Con(AllP, ExiQ)); Imp (Q, Dis(AllP, ExiQ)); Imp (Q, Imp(AllP, ExiQ));
         Con (Con(AllP, ExiQ), P); Con (Dis(AllP, ExiQ), P); Con (Imp(AllP, ExiQ), P);
         Con (Q, Con(AllP, ExiQ)); Con (Q, Dis(AllP, ExiQ)); Con (Q, Imp(AllP, ExiQ));
         Dis (Con(AllP, ExiQ), P); Dis (Dis(AllP, ExiQ), P); Dis (Imp(AllP, ExiQ), P);
         Dis (Q, Con(AllP, ExiQ)); Dis (Q, Dis(AllP, ExiQ)); Dis (Q, Imp(AllP, ExiQ))]    
    let renamed_formulas = List.map renameQuantifiers formulas

    static member TestCases =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCases")>]
    member this.TestCNFEquiv (i) = 
        let formula = renamed_formulas[i]
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    [<Test>]
    member this.ConAll () =
        let formula = Con (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    [<Test>]
    member this.DisAll () =
        let formula = Dis (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.NegAll () =
        let formula = Neg (All ("x", Pred ("P", [Var "x"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
      
    [<Test>]
    member this.ImpAll () =
        let formula = Imp (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let box_proof = makeBoxProof proof_from_renaming
        
        // printfn "BOXPROVER:\n%A" (ppBoxProver "p" (pred_fun_arities, antecedents_to, succedent, proof_to_renaming))
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ConExi () =
        let formula = Con (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    [<Test>]
    member this.DisExi () =
        let formula = Dis (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        
        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "%s" (ppBoxProof box_proof)

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.NegExi () =
        let formula = Neg (Exi ("x", Pred ("P", [Var "x"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
      
    [<Test>]
    member this.ImpExi () =
        let formula = Imp (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "%s" (ppBoxProof box_proof)

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegNegAll () =
        let formula = Neg (Neg (All ("x", Pred ("P", [Var "x"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegConAll () =
        let formula = Neg (Con (All ("x", Pred ("P", [Var "x"])), All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegDisExi () =
        let stand_in = Pred ("E", [])
        let formula = Neg (Dis (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"]))))
        // let formula = Neg (Dis (stand_in, Exi ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        // let box_proof = makeBoxProof proof_from_renaming
        // printfn "%s" (ppBoxProof box_proof)
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ConNegAll () =
        let formula =  Con (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.DisNegAll () =
        let formula =  Dis (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.ImpNegAll () =
        let formula =  Imp (Neg (All ("x", Pred ("P", [Var "x"]))), Neg (All ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.NegImpExi () =
        let formula = Neg (Imp (Exi ("x", Pred ("P", [Var "x"])), Exi ("x'", Pred ("Q", [Var "x'"]))))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

    [<Test>]
    member this.ImpNegExi () =
        // let f () = 
        //     let formula =  Imp (Neg (All ("x", Pred ("P", [Var "x"]))), All ("x'", Pred ("Q", [Var "x'"])))
        //     let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        //     let result_to_renaming   = check true proof_to_renaming
        //     let result_from_renaming = check true proof_from_renaming
        //     Assert.IsNull(result_to_renaming)
        //     Assert.IsNull(result_from_renaming)
        // let thread = 
        //     new Thread(ThreadStart f, 256 * 1024 * 1024)
        let formula =  Imp (Neg (All ("x", Pred ("P", [Var "x"]))), All ("x'", Pred ("Q", [Var "x'"])))
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming
        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
        // thread.Start()
        // thread.Join()

    [<Test>]
    member this.DifficultTest () =
        let f1 = All ("a", Pred ("A", [Var "a"]))
        let f2 = Exi ("b", Pred ("B", [Var "b"]))
        let f3 = All ("c", Pred ("C", [Var "c"]))
        let f4 = Exi ("d", Pred ("D", [Var "d"]))
        let stand_in = Pred ("E", [])
        let formula = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        // let formula = Imp (Neg (Dis (f1, f2)), stand_in)
        let proof_to_renaming, proof_from_renaming = pnfEquvilenceProof formula false

        // let box_proof = makeBoxProof proof_to_renaming
        // printfn "OURS:\n%s" (ppBoxProof box_proof)

        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
    
    [<Test>]
    member this.DifficultTestAllTheWay () =
        let f1 = All ("x", Pred ("A", [Var "x"]))
        let f2 = Exi ("x", Pred ("B", [Var "x"]))
        let f3 = All ("x", Pred ("C", [Var "x"]))
        let f4 = Exi ("x", Pred ("D", [Var "x"]))
        let formula = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        let proof_to_pcnf, proof_from_renaming = pcnfEquvilenceProof formula true

        let box_proof = makeBoxProof proof_to_pcnf
        printfn "%s" (ppBoxProof box_proof)
        // let box_proof = ppBoxProver "p" proof_to_pcnf
        // printfn "%s" box_proof

        let result_to_pcnf       = check true proof_to_pcnf
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_pcnf)
        Assert.IsNull(result_from_renaming)

[<TestFixture>]
type TestPCNF () =
    let P = Pred ("P", [Var "x"])
    let Q = Pred ("Q", [Var "x"])
    let AllP = All ("x", P)
    let AllQ = All ("x", Q)
    let ExiP = Exi ("x", P)
    let ExiQ = Exi ("x", Q)
    let formulas = 
        [Neg AllP; Imp (AllP, AllQ); Con (AllP, AllQ); Dis (AllP, AllQ);
         Neg ExiP; Imp (ExiP, ExiQ); Con (ExiP, ExiQ); Dis (ExiP, ExiQ);
         Imp (AllP, ExiQ); Con (AllP, ExiQ); Dis (AllP, ExiQ);
         Imp (ExiP, AllQ); Con (ExiP, AllQ); Dis (ExiP, AllQ);
         Neg (Neg AllP); Neg (Imp (AllP, AllQ)); Neg (Con (AllP, AllQ)); Neg (Dis (AllP, AllQ));
         Neg (Neg ExiP); Neg (Imp (ExiP, ExiQ)); Neg (Con (ExiP, ExiQ)); Neg (Dis (ExiP, ExiQ));
         Neg (Imp (AllP, ExiQ)); Neg (Con (AllP, ExiQ)); Neg (Dis (AllP, ExiQ));
         Neg (Imp (ExiP, AllQ)); Neg (Con (ExiP, AllQ)); Neg (Dis (ExiP, AllQ));
         Imp (Neg AllP, AllQ); Con (Neg AllP, AllQ); Dis (Neg AllP, AllQ);
         Imp (Neg ExiP, ExiQ); Con (Neg ExiP, ExiQ); Dis (Neg ExiP, ExiQ);
         Imp (Neg AllP, ExiQ); Con (Neg AllP, ExiQ); Dis (Neg AllP, ExiQ);
         Imp (Neg ExiP, AllQ); Con (Neg ExiP, AllQ); Dis (Neg ExiP, AllQ);
         Imp (AllP, Neg AllQ); Con (AllP, Neg AllQ); Dis (AllP, Neg AllQ);
         Imp (ExiP, Neg ExiQ); Con (ExiP, Neg ExiQ); Dis (ExiP, Neg ExiQ);
         Imp (AllP, Neg ExiQ); Con (AllP, Neg ExiQ); Dis (AllP, Neg ExiQ);
         Imp (ExiP, Neg AllQ); Con (ExiP, Neg AllQ); Dis (ExiP, Neg AllQ);
         Imp (Neg AllP, Neg AllQ); Con (Neg AllP, Neg AllQ); Dis (Neg AllP, Neg AllQ);
         Imp (Neg ExiP, Neg ExiQ); Con (Neg ExiP, Neg ExiQ); Dis (Neg ExiP, Neg ExiQ);
         Imp (Neg AllP, Neg ExiQ); Con (Neg AllP, Neg ExiQ); Dis (Neg AllP, Neg ExiQ);
         Imp (Neg ExiP, Neg AllQ); Con (Neg ExiP, Neg AllQ); Dis (Neg ExiP, Neg AllQ);
         Imp (Con(AllP, ExiQ), P); Imp (Dis(AllP, ExiQ), P); Imp (Imp(AllP, ExiQ), P);
         Imp (Q, Con(AllP, ExiQ)); Imp (Q, Dis(AllP, ExiQ)); Imp (Q, Imp(AllP, ExiQ));
         Con (Con(AllP, ExiQ), P); Con (Dis(AllP, ExiQ), P); Con (Imp(AllP, ExiQ), P);
         Con (Q, Con(AllP, ExiQ)); Con (Q, Dis(AllP, ExiQ)); Con (Q, Imp(AllP, ExiQ));
         Dis (Con(AllP, ExiQ), P); Dis (Dis(AllP, ExiQ), P); Dis (Imp(AllP, ExiQ), P);
         Dis (Q, Con(AllP, ExiQ)); Dis (Q, Dis(AllP, ExiQ)); Dis (Q, Imp(AllP, ExiQ))]    
    let pnf_formulas = List.map renameQuantifiers formulas |> List.map toPNF

    static member TestCases =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCases")>]
    member this.TestCNFEquiv (i) = 
        let formula = pnf_formulas[i]
        let f_pcnf = toPCNF formula
        let proof_to_renaming, proof_from_renaming = pcnfEquvilenceProof formula true
        let result_to_renaming   = check true proof_to_renaming
        let result_from_renaming = check true proof_from_renaming

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)
namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open CNF
open ProofChecker
open BoxProofSyntax
open FormulaGenerator
open TruthTable


[<TestFixture>]
type TestImplFreeFormula () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    [<Test>]
    member this.DirectImplication () =
        let formula = Imp (P, Q)
        let expected = Dis (Neg P, Q)
        let result = toImplFree formula
        Assert.That((expected = result), Is.True)
    
    [<Test>]
    member this.NegImplication () =
        let formula = Neg (Imp (P, Q))
        let expected = Neg (Dis (Neg P, Q))
        let result = toImplFree formula
        Assert.That((expected = result), Is.True)
    
    [<Test>]
    member this.NoImplication () =
        let formula = Neg (Con (Dis(P, Q), Q))
        let expected = Neg (Con (Dis(P, Q), Q))
        let result = toImplFree formula
        Assert.That((expected = result), Is.True)
    
    // Test the rest of the propositional connectives of implFreeFormula, though it is quite a simple function that follows the book's implication very closely.

[<TestFixture>]
type TestImplFreeProofs () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]

    [<Test>]
    member this.DirectImplication () =
        let formula = Imp (P, Q)
        let succedent = toImplFree formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = toImplFreeProof formula succedent premise
        let proof_from_impl_free = fromImplFreeProof succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)
    [<Test>]
    member this.NegImplication () =
        let formula = Neg (Imp (P, Q))
        let succedent = toImplFree formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = toImplFreeProof formula succedent premise
        let proof_from_impl_free = fromImplFreeProof succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)
    [<Test>]
    member this.DisConImplication () =
        let formula = Dis (Con (P, Q), Imp (P, Q))
        let succedent = toImplFree formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = toImplFreeProof formula succedent premise
        let proof_from_impl_free = fromImplFreeProof succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)
    [<Test>]
    member this.NegDisConImplication () =
        let formula = Neg (Dis (Con (P, Q), Imp (P, Q)))
        let succedent = toImplFree formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = toImplFreeProof formula succedent premise
        let proof_from_impl_free = fromImplFreeProof succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)

[<TestFixture>]
type TestNNFFormula () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    [<Test>]
    member this.TestPred () =
        let formula = P
        let result = toNNF formula
        let expected = P
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestNegNeg () =
        let formula = Neg (Neg P)
        let result = toNNF formula
        let expected = P
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestCon () =
        let formula = Con (Neg (Neg P), Q)
        let result = toNNF formula
        let expected = Con (P, Q)
        Assert.AreEqual(expected, result)


    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let result = toNNF formula
        let expected = Dis (P, Q)
        Assert.AreEqual(expected, result)



    [<Test>]
    member this.TestNegCon () =
        let formula = Neg (Con (P, Q))
        let result = toNNF formula
        let expected = Dis (Neg P, Neg Q)
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestNegDis () =
        let formula = Neg (Dis (P, Q))
        let result = toNNF formula
        let expected = Con (Neg P, Neg Q)
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestNegDisNegConCon () =
        let formula = Neg (Dis (Neg (Con (P, Q)), Con (Q, P)))
        let result = toNNF formula
        let expected = Con (Con (P, Q), Dis (Neg Q, Neg P))
        Assert.AreEqual(expected, result)

[<TestFixture>]
type TestNNFProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
    let premise = Assumption "Premise"

    [<Test>]
    member this.TestPred () =
        let formula = P
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)
    
    [<Test>]
    member this.TestNegNeg () =
        let formula = Neg (Neg P)
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestCon () =
        let formula = Con (Neg (Neg P), Q)
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestNegCon () =
        let formula = Neg (Con (P, Q))
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestNegDis () =
        let formula = Neg (Dis (P, Q))
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)
    
    [<Test>]
    member this.TestNegDisNegConCon () =
        let formula = Neg (Dis (Neg (Con (P, Q)), Con (Q, P)))
        let succedent = toNNF formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise
        let proof_to_NNF = toNNFProof formula succedent premise
        let proof_from_NNF = fromNNFProof succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

[<TestFixture>]
type TestCNFFormula () =
    let P = Pred ("P", [])  
    let Q = Pred ("Q", [])
    let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
    
    [<Test>]
    member this.TestPred () =
        let formula = P
        let result = toCNF formula
        let expected = P
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestNeg () =
        let formula = Neg P
        let result = toCNF formula
        let expected = Neg P
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestCon () =
        let formula = Con (P, Q)
        let result = toCNF formula
        let expected = Con (P, Q)
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let result = toCNF formula
        let expected = formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestNegCon () =
        let formula = Con (Neg P, Neg Q)
        let result = toCNF formula
        let expected = Con (Neg P, Neg Q)
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestConConDis () =
        let formula = Con (Con (P, Q), Dis (Neg Q, Neg P))
        let result = toCNF formula
        let expected = Con (Con (P, Q), Dis (Neg Q, Neg P))
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestDisDisCon () =
        let formula = Dis (Dis (P, Q), Con (Q, P))
        let result = toCNF formula
        let expected = Con(Dis (Dis (P, Q), Q), Dis (Dis (P, Q), P))
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.TestDisConDis () =
        let formula = Dis (Con (P, Q), Dis (Neg Q, Neg P))
        let result = toCNF formula
        let expected = Con (Dis (P, Dis (Neg Q, Neg P)), Dis (Q, Dis (Neg Q, Neg P)))
        Assert.AreEqual(expected, result)

[<TestFixture>]
type TestCNFProof () =
    let P = Pred ("P", [])  
    let Q = Pred ("Q", [])
    let premise = Assumption "Premise"
    let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]   

    [<Test>]
    member this.TestPred () =
        let formula = P
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestNeg () =
        let formula = Neg P
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

    [<Test>]
    member this.TestCon () =
        let formula = Con (P, Q)
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

    [<Test>]
    member this.TestNegCon () =
        let formula = Con (Neg P, Neg Q)
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestConConDis () =
        let formula = Con (Con (P, Q), Dis (Neg Q, Neg P))
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestDisDisCon () =
        let formula = Dis (Dis (P, Q), Con (Q, P))
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestDisConDis () =
        let formula = Dis (Con (P, Q), Dis (Neg Q, Neg P))
        let succedent = toCNF formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise
        let proof_to_CNF = toCNFProof formula succedent premise
        let proof_from_CNF = fromCNFProof succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

[<TestFixture>]
type TestCNFEquivalenceProofs () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let U = Pred ("U", [])  
    let test0 = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
    let test1 = Imp (Con (P, Imp (Neg Q, Neg P)), Q)
    let test2 = Dis (Neg (Imp (Dis (P, Q), Con (R, S))), Con (Imp (T, U), Imp (U, T)))
    let test3 = Imp (P, Q)
    let test4 = Neg (Con (P, Q))
    let test5 = Neg (Neg (Dis (Q, P)))
    let test6 = Imp (Con (Dis (Q, P), Neg (S)),Dis (Q, Imp (T, U)))
    let test7 = Imp (Imp (Imp (P, Q), R), Con (Imp (S, T), U))
    let test8 = Dis (Neg (Neg (Con (Q, R))), Imp (S, Neg (T)))
    let test9 = Imp (P, Dis (Q, Imp (R, Dis (S, T))))
    let test10 = Neg (Con (Dis (Neg P, Q), Dis (R, Neg S)))
    let test11 = Con (Dis (P, Imp (Q, R)), Imp (Neg (Dis (S, T)), U))
    let formulas = [test0; test1; test2; test3; test4; test5; test6; test7; test8; test9; test10; test11]

    static member TestCases =
        seq { for i in 0 .. 11 -> [| box i |] }
    [<TestCaseSource("TestCases")>]
    member this.TestCNFEquiv (i) = 
        let formula = formulas[i]
        let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula

        let result_to_CNF = check true proofschema1
        let result_from_CNF = check true proofschema2

        Assert.Null(result_to_CNF)
        Assert.Null(result_from_CNF)
        
        let validity_from_truth_table = getTruthTable formula |> validTruthTable
        let validity_from_cnf = validCNFFormula cnf_formula
        Assert.AreEqual(validity_from_truth_table, validity_from_cnf)


    [<TestCase(1000)>]
    member this.RandomFormula (n: int) =
        for i = 0 to n do
            let formula = generatorMediumFormula ()
            
            let (cnf_formula, (proofschema1, proofschema2)) = CNFFormulaEquivalence formula

            let result_to_CNF = check true proofschema1
            let result_from_CNF = check true proofschema2

            Assert.Null(result_to_CNF)
            Assert.Null(result_from_CNF)
            
            let validity_from_truth_table = getTruthTable formula |> validTruthTable
            let validity_from_cnf = validCNFFormula cnf_formula
            Assert.AreEqual(validity_from_truth_table, validity_from_cnf)

[<TestFixture>]
type TestCNFValidityProofs () =
    [<TestCase(100)>]
    member this.RandomFormula (n: int) =

        let valid_CNF_formulas =
            genNValidMediumFormula n
            |> List.map putFormulaOnCNFFormula
        
        let testProofOfValidityForCNFFormula proof_name cnf_formula =
            let pred_fun_arities = extractPredFunArities cnf_formula
            let antecedents = Map.empty
            let succedent = cnf_formula
            let proof = validCNFFormulaProof cnf_formula
            Assert.Null(check true (pred_fun_arities, antecedents, succedent, proof))
        
        List.iteri (fun i f -> testProofOfValidityForCNFFormula (sprintf "Valid_CNF_Formula_Proof_%i" i) f) valid_CNF_formulas

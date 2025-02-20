namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open CNF
open ProofChecker
open BoxProofSyntax


[<TestFixture>]
type TestImplFreeFormula () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    [<Test>]
    member this.DirectImplication () =
        let formula = Imp (P, Q)
        let expected = Dis (Neg P, Q)
        let result = implFreeFormula formula
        Assert.That((expected = result), Is.True)
    
    [<Test>]
    member this.NegImplication () =
        let formula = Neg (Imp (P, Q))
        let expected = Neg (Dis (Neg P, Q))
        let result = implFreeFormula formula
        Assert.That((expected = result), Is.True)
    
    [<Test>]
    member this.NoImplication () =
        let formula = Neg (Con (Dis(P, Q), Q))
        let expected = Neg (Con (Dis(P, Q), Q))
        let result = implFreeFormula formula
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
        let succedent = implFreeFormula formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = implToImplFree formula succedent premise
        let proof_from_impl_free = implFreeToImpl succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)
    [<Test>]
    member this.NegImplication () =
        let formula = Neg (Imp (P, Q))
        let succedent = implFreeFormula formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = implToImplFree formula succedent premise
        let proof_from_impl_free = implFreeToImpl succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)
    [<Test>]
    member this.DisConImplication () =
        let formula = Dis (Con (P, Q), Imp (P, Q))
        let succedent = implFreeFormula formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = implToImplFree formula succedent premise
        let proof_from_impl_free = implFreeToImpl succedent formula premise

        let result_to_impl_free = check true (pred_fun_arities, antecedents_to_impl_free, succedent, proof_to_impl_free)
        let result_from_impl_free = check true (pred_fun_arities, antecedents_from_impl_free, formula, proof_from_impl_free)

        Assert.That((result_to_impl_free = ()), Is.True)
        Assert.That((result_from_impl_free = ()), Is.True)
    [<Test>]
    member this.NegDisConImplication () =
        let formula = Neg (Dis (Con (P, Q), Imp (P, Q)))
        let succedent = implFreeFormula formula
        let antecedents_to_impl_free = Map.ofList [("Premise", formula)]
        let antecedents_from_impl_free = Map.ofList [("Premise", succedent)]
        
        let premise = Assumption "Premise"
        let proof_to_impl_free = implToImplFree formula succedent premise
        let proof_from_impl_free = implFreeToImpl succedent formula premise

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
        let result = NNFFormula formula
        let expected = P
        Assert.That((result = expected), Is.True)
    
    [<Test>]
    member this.TestNegNeg () =
        let formula = Neg (Neg P)
        let result = NNFFormula formula
        let expected = P
        Assert.That((result = expected), Is.True)

    [<Test>]
    member this.TestCon () =
        let formula = Con (Neg (Neg P), Q)
        let result = NNFFormula formula
        let expected = Con (P, Q)
        Assert.That((result = expected), Is.True)


    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let result = NNFFormula formula
        let expected = Dis (P, Q)
        Assert.That((result = expected), Is.True)



    [<Test>]
    member this.TestNegCon () =
        let formula = Neg (Con (P, Q))
        let result = NNFFormula formula
        let expected = Dis (Neg P, Neg Q)
        Assert.That((result = expected), Is.True)

    [<Test>]
    member this.TestNegDis () =
        let formula = Neg (Dis (P, Q))
        let result = NNFFormula formula
        let expected = Con (Neg P, Neg Q)
        Assert.That((result = expected), Is.True)
    
    [<Test>]
    member this.TestNegDisNegConCon () =
        let formula = Neg (Dis (Neg (Con (P, Q)), Con (Q, P)))
        let result = NNFFormula formula
        let expected = Con (Con (P, Q), Dis (Neg Q, Neg P))
        Assert.That((result = expected), Is.True)

[<TestFixture>]
type TestNNFProof () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
    let premise = Assumption "Premise"

    [<Test>]
    member this.TestPred () =
        let formula = P
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)
    
    [<Test>]
    member this.TestNegNeg () =
        let formula = Neg (Neg P)
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestCon () =
        let formula = Con (Neg (Neg P), Q)
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestNegCon () =
        let formula = Neg (Con (P, Q))
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)

    [<Test>]
    member this.TestNegDis () =
        let formula = Neg (Dis (P, Q))
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

        let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
        let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
        Assert.That((result_to_NNF = ()), Is.True)
        Assert.That((result_from_NNF = ()), Is.True)
    
    [<Test>]
    member this.TestNegDisNegConCon () =
        let formula = Neg (Dis (Neg (Con (P, Q)), Con (Q, P)))
        let succedent = NNFFormula formula
        let antecedents_to_NNF = Map.ofList [("Premise", formula)]
        let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

        let proof_to_NNF = toNNFFormula formula succedent premise
        let proof_from_NNF = fromNNFFormula succedent formula premise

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
        let result = CNFFormula formula
        let expected = P
        Assert.That((result = expected), Is.True)
    
    [<Test>]
    member this.TestNeg () =
        let formula = Neg P
        let result = CNFFormula formula
        let expected = Neg P
        Assert.That((result = expected), Is.True)

    [<Test>]
    member this.TestCon () =
        let formula = Con (P, Q)
        let result = CNFFormula formula
        let expected = Con (P, Q)
        Assert.That((result = expected), Is.True)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let result = CNFFormula formula
        let expected = formula
        Assert.That((result = expected), Is.True)

    [<Test>]
    member this.TestNegCon () =
        let formula = Con (Neg P, Neg Q)
        let result = CNFFormula formula
        let expected = Con (Neg P, Neg Q)
        Assert.That((result = expected), Is.True)
    
    [<Test>]
    member this.TestConConDis () =
        let formula = Con (Con (P, Q), Dis (Neg Q, Neg P))
        let result = CNFFormula formula
        let expected = Con (Con (P, Q), Dis (Neg Q, Neg P))
        Assert.That((result = expected), Is.True)
    
    [<Test>]
    member this.TestDisDisCon () =
        let formula = Dis (Dis (P, Q), Con (Q, P))
        let result = CNFFormula formula
        let expected = Con(Dis (Dis (P, Q), Q), Dis (Dis (P, Q), P))
        Assert.That((result = expected), Is.True)
    
    [<Test>]
    member this.TestDisConDis () =
        let formula = Dis (Con (P, Q), Dis (Neg Q, Neg P))
        let result = CNFFormula formula
        let expected = Con (Dis (P, Dis (Neg Q, Neg P)), Dis (Q, Dis (Neg Q, Neg P)))
        Assert.That((result = expected), Is.True)

[<TestFixture>]
type TestCNFProof () =
    let P = Pred ("P", [])  
    let Q = Pred ("Q", [])
    let premise = Assumption "Premise"
    let pred_fun_arities = Map.ofList [("P", (PredType, 0)) ; ("Q", (PredType, 0))]
    

// [<Test>]
//     member this.TestPred () =
//         let formula = P
//         let succedent = NNFFormula formula
//         let antecedents_to_NNF = Map.ofList [("Premise", formula)]
//         let antecedents_from_NNF = Map.ofList [("Premise", succedent)]

//         let premise = Assumption "Premise"
//         let proof_to_NNF = toNNFFormula formula succedent premise
//         let proof_from_NNF = fromNNFFormula succedent formula premise

//         let result_to_NNF = check true (pred_fun_arities, antecedents_to_NNF, succedent, proof_to_NNF)
//         let result_from_NNF = check true (pred_fun_arities, antecedents_from_NNF, formula, proof_from_NNF)
        
//         Assert.That((result_to_NNF = ()), Is.True)
//         Assert.That((result_from_NNF = ()), Is.True)
   

    [<Test>]
    member this.TestPred () =
        let formula = P
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestNeg () =
        let formula = Neg P
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

    [<Test>]
    member this.TestCon () =
        let formula = Con (P, Q)
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

    [<Test>]
    member this.TestDis () =
        let formula = Dis (P, Q)
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

    [<Test>]
    member this.TestNegCon () =
        let formula = Con (Neg P, Neg Q)
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestConConDis () =
        let formula = Con (Con (P, Q), Dis (Neg Q, Neg P))
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestDisDisCon () =
        let formula = Dis (Dis (P, Q), Con (Q, P))
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)
    
    [<Test>]
    member this.TestDisConDis () =
        let formula = Dis (Con (P, Q), Dis (Neg Q, Neg P))
        let succedent = CNFFormula formula
        let antecedents_to_CNF = Map.ofList [("Premise", formula)]
        let antecedents_from_CNF = Map.ofList [("Premise", succedent)]
        
        let proof_to_CNF = toCNFFormula formula succedent premise
        let proof_from_CNF = fromCNFFormula succedent formula premise

        let result_to_CNF = check true (pred_fun_arities, antecedents_to_CNF, succedent, proof_to_CNF)
        let result_from_CNF = check true (pred_fun_arities, antecedents_from_CNF, formula, proof_from_CNF)

        Assert.That((result_to_CNF = ()), Is.True)
        Assert.That((result_from_CNF = ()), Is.True)

namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
// let rec ppFormulaHelper f i =
//     let ppF = addNecessaryParen (i+1) f
//     match f with
//     | Top -> "⊤"
//     | Bot -> "⊥"
//     | Neg (Eq  (t1, t2)) -> sprintf "%s ≠ %s" (ppTerm t1) (ppTerm t2)
//     | Neg f' -> sprintf "¬%s" (ppF f' Right)
//     | Con (f1, f2) -> sprintf "%s ∧ %s" (ppF f1 Left) (ppF f2 Right) //⋀ ∧
//     | Dis (f1, f2) -> sprintf "%s ∨ %s" (ppF f1 Left) (ppF f2 Right) //⋁ ∨
//     | Imp (f1, f2) -> sprintf "%s → %s" (ppF f1 Left) (ppF f2 Right) 
//     | Pred (pn, terms) ->
//       if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
//       else pn
//     | All (x, f) -> sprintf "∀%s. %s" x (ppF f Right)
//     | Exi (x, f) -> sprintf "∃%s. %s" x (ppF f Right)
//     | Eq  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)
[<TestFixture>]
type FormulaPrintingTest () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    [<Test>]
    member this.TestCon1 () = 
        let formula = Con (Con(P, Q), P)
        let result = ppFormula formula
        let expected = "P ∧ Q ∧ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestCon2 () = 
        let formula = Con (P, Con(Q, P))
        let result = ppFormula formula
        let expected = "P ∧ (Q ∧ P)"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDis1 () = 
        let formula = Dis (Dis(P, Q), P)
        let result = ppFormula formula
        let expected = "P ∨ Q ∨ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDis2 () = 
        let formula = Dis (P, Dis(Q, P))
        let result = ppFormula formula
        let expected = "P ∨ (Q ∨ P)"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestConDis1 () = 
        let formula = Con (P, Dis(Q, P))
        let result = ppFormula formula
        let expected = "P ∧ (Q ∨ P)"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestConDis2 () = 
        let formula = Con (Dis (P, Q), P)
        let result = ppFormula formula
        let expected = "(P ∨ Q) ∧ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDisCon1 () = 
        let formula = Dis (Con (P, Q), P)
        let result = ppFormula formula
        let expected = "P ∧ Q ∨ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDisCon2 () = 
        let formula =  Dis (P, Con (Q, P))
        let result = ppFormula formula
        let expected = "P ∨ Q ∧ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestImp1 () = 
        let formula = Imp (Imp(P, Q), P)
        let result = ppFormula formula
        let expected = "(P → Q) → P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestImp2 () = 
        let formula = Imp (P, Imp(Q, P))
        let result = ppFormula formula
        let expected = "P → Q → P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestImpCon1 () = 
        let formula = Imp (Con (P, Q), P)
        let result = ppFormula formula
        let expected = "P ∧ Q → P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestImpCon2 () = 
        let formula = Imp (P, Con (Q, P))
        let result = ppFormula formula
        let expected = "P → Q ∧ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestConImp1 () = 
        let formula = Con (Imp (P, Q), P)
        let result = ppFormula formula
        let expected = "(P → Q) ∧ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestConImp2 () = 
        let formula = Con (P, Imp (Q, P))
        let result = ppFormula formula
        let expected = "P ∧ (Q → P)"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestImpDis1 () = 
        let formula = Imp (Dis (P, Q), P)
        let result = ppFormula formula
        let expected = "P ∨ Q → P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestImpDis2 () = 
        let formula = Imp (P, Dis (Q, P))
        let result = ppFormula formula
        let expected = "P → Q ∨ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDisImp1 () = 
        let formula = Dis (Imp (P, Q), P)
        let result = ppFormula formula
        let expected = "(P → Q) ∨ P"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.TestDisImp2 () = 
        let formula = Dis (P, Imp (Q, P))
        let result = ppFormula formula
        let expected = "P ∨ (Q → P)"
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.NegEq () = 
        let formula = Neg (Eq (Var "x" , Var "y"))
        let result = ppFormula formula
        let expected = "x ≠ y"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.All () = 
        let formula = Con (All ("x", P), All ("y", Q))
        let result = ppFormula formula
        let expected = "(∀x. P) ∧ ∀y. Q"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Exi () = 
        let formula = Dis (Exi ("x", P), Exi ("y", Q))
        let result = ppFormula formula
        let expected = "(∃x. P) ∨ ∃y. Q"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.ExiAll () = 
        let formula = Con (Exi ("x", All ("x", P)), Exi ("y", All ("y", Q)))
        let result = ppFormula formula
        let expected = "(∃x. ∀x. P) ∧ ∃y. ∀y. Q"
        Assert.AreEqual(expected, result)
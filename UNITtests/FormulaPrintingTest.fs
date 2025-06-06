namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open ParseFormula

[<TestFixture>]
type FormulaPrintingTest () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])

    [<Test>]
    member this.TestRoundTripAllPropositionalSize6Props2 () =
        let formulas = FormulaGenerator.generateAllFormulasOfSize 6 [P; Q]
        for formula in formulas do
            let formula_string = ppFormula formula
            let formula_parsed_opt = parseFormula formula_string
            match formula_parsed_opt with
            | Some formula_parsed ->
                Assert.AreEqual (formula, formula_parsed)
            | None -> Assert.Fail()
    
    [<Test>]
    member this.TestRoundTrip1000RandomPredicateLogicFormula () =
        for i=0 to 1000 do
            let rng = Random(i)
            let var_names = ["x"; "y"; "z"; "t"; "u"]
            let terms_vars = var_names |> List.map (fun vn -> Var vn)
            let pred_names = ["P"; "Q"; "R"; "S"; "T"; "U"]
            let preds = pred_names |> List.collect (fun pn -> terms_vars |> List.map (fun t -> Pred (pn, [t])))
            let parameters = var_names |> List.map (fun x -> x, Unit)
            let max_depth = 8
            let formula = FormulaGenerator.generateRandomFormula rng terms_vars preds parameters max_depth true
            let formula_string = ppFormula formula
            let formula_parsed_opt = parseFormula formula_string
            match formula_parsed_opt with
            | Some formula_parsed ->
                Assert.AreEqual (formula, formula_parsed)
            | None -> Assert.Fail()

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
        let formula = Con (All (("x", Unit), P), All (("y", Unit), Q))
        let result = ppFormula formula
        let expected = "(∀x. P) ∧ ∀y. Q"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Exi () = 
        let formula = Dis (Exi (("x", Unit), P), Exi (("y", Unit), Q))
        let result = ppFormula formula
        let expected = "(∃x. P) ∨ ∃y. Q"
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.ExiAll () = 
        let formula = Con (Exi (("x", Unit), All (("x", Unit), P)), Exi (("y", Unit), All (("y", Unit), Q)))
        let result = ppFormula formula
        let expected = "(∃x. ∀x. P) ∧ ∃y. ∀y. Q"
        Assert.AreEqual(expected, result)
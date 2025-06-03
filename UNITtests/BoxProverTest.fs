namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open BoxProofSyntax
open BoxProverPrinter


[<TestFixture>]
type TestMakeReplacementFormula () =

    [<Test>]
    member this.Test1 () =
        let eq = Eq_b (Var "x", Var "y")
        let f = Eq_b (Var "x", Var "x")
        let f' = Eq_b (Var "y", Var "x")
        let (rvar, new_formula) = replacementFormula eq f f'
        let expected = Eq_b (Var rvar, Var "x")
        Assert.AreEqual(new_formula, expected)
    
    [<Test>]
    member this.Test2 () =
        let eq = Eq_b (Var "r", Var "y")
        let f = Eq_b (Var "r", Var "r")
        let f' = Eq_b (Var "y", Var "r")
        let (rvar, new_formula) = replacementFormula eq f f'
        let expected = Eq_b (Var rvar, Var "r")
        Assert.AreEqual(new_formula, expected)
    
    [<Test>]
    member this.Test3 () =
        let eq = Eq_b (Var "x", Fun ("f", [Var "x" ; Var "y"]))
        let f =  Con_b (Pred_b ("P", [Var "x"; Var "y"]), All_b ("x'", Dis_b (Eq_b (Var "x", Var "y"), Exi_b ("x", Eq_b (Var "x", Var "y")))))
        let f' =  Con_b (Pred_b ("P", [Fun ("f", [Var "x" ; Var "y"]); Var "y"]), All_b ("x'", Dis_b (Eq_b (Fun ("f", [Var "x" ; Var "y"]), Var "y"), Exi_b ("x", Eq_b (Var "x", Var "y")))))
        let (rvar, new_formula) = replacementFormula eq f f'
        let expected = Con_b (Pred_b ("P", [Var rvar; Var "y"]), All_b ("x'", Dis_b (Eq_b (Var rvar, Var "y"), Exi_b ("x", Eq_b (Var "x", Var "y")))))
        Assert.AreEqual(new_formula, expected)
    
    [<Test>]
    member this.Test4 () =
        let eq = Eq_b (Var "r", Var "y")
        let f = Con_b (Eq_b (Var "y", Var "r"), Eq_b (Var "r", Var "r"))
        let f' = Con_b (Eq_b (Var "y", Var "y"), Eq_b (Var "y", Var "r"))
        let (rvar, new_formula) = replacementFormula eq f f'
        let expected = Con_b (Eq_b (Var "y", Var rvar), Eq_b (Var rvar, Var "r"))
        Assert.AreEqual(new_formula, expected)
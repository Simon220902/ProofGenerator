namespace ProofCheckerFormula.Tests

open NUnit.Framework
open ProofSyntax
open Skolemization

[<TestFixture>]
type TestSkolemization () =
    [<Test>]
    member this.Test () =   
        let f = Exi (("x", "Uni"), All (("y", "Uni"), Exi (("z", "Uni"), Pred ("P", [Var "x"; Var "y"; Var "z"]))))
        let expected = All (("y", "Uni"), Pred ("P", [Fun ("f_SNF1", []); Var "y"; Fun ("f_SNF2", [Var "y"])]))
        let result = toSNF f
        Assert.AreEqual (expected, result)
namespace ProofCheckerFormula.Tests

open NUnit.Framework
open ProofSyntax
open Skolemization

[<TestFixture>]
type TestSkolemization () =
    [<Test>]
    member this.Test () =   
        let f = Exi (("x", Unit), All (("y", Unit), Exi (("z", Unit), Pred ("P", [Var "x"; Var "y"; Var "z"]))))
        let expected = All (("y", Unit), Pred ("P", [Fun ("f_SNF1", []); Var "y"; Fun ("f_SNF2", [Var "y"])]))
        let result = toSNF f
        Assert.AreEqual (expected, result)
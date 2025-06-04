namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open Substitute

[<TestFixture>]
type TestSubstitute () =
    [<Test>]
    member this.Test1 () =
        let formula = Pred ("P", [Var "x"])
        let expected = Pred ("P", [Var "y"])
        let term = Var "y"
        let v    = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result) 
    
    [<Test>]
    member this.Test2 () =
        let formula = Pred ("P", [Var "z"])
        let expected = Pred ("P", [Var "z"])
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test3 () =
        let formula = Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"]))
        let expected = Con (Pred ("P", [Var "z"]), Pred ("Q", [Var "y"]))
        let term = Var "z"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test4 () =
        let formula = Dis (Pred ("P", [Var "a"]), Pred ("Q", [Var "b"]))
        let expected = Dis (Pred ("P", [Fun ("f", [Var "x"])]), Pred ("Q", [Var "b"]))
        let term = Fun ("f", [Var "x"])
        let v = "a"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test5 () =
        let formula = Imp (Pred ("P", [Var "x"]), Pred ("Q", [Var "x"]))
        let expected = Imp (Pred ("P", [Var "y"]), Pred ("Q", [Var "y"]))
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test6 () =
        let formula = All (("x", Unit), Pred ("P", [Var "x"]))
        let expected = All (("x", Unit), Pred ("P", [Var "x"]))
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test7 () =
        let formula = Exi (("y", Unit), Pred ("P", [Var "x"]))
        let expected = Exi (("y", Unit), Pred ("P", [Var "z"]))
        let term = Var "z"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test8 () =
        let formula = Eq (Var "x", Var "y")
        let expected = Eq (Var "z", Var "y")
        let term = Var "z"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test9 () =
        let formula = Neg (Pred ("P", [Var "x"]))
        let expected = Neg (Pred ("P", [Var "y"]))
        let term = Var "y"
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test10 () =
        let formula = Con (Neg (Pred ("P", [Var "x"])), Top)
        let expected = Con (Neg (Pred ("P", [Fun ("f", [Var "y"])])), Top)
        let term = Fun ("f", [Var "y"])
        let v = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test11 () =
        let formula = Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "z"]))
        let expected = Con (Pred ("P", [Var "y"]), Pred ("Q", [Var "z"]))
        let term = Var "y"
        let v    = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test12 () =
        let formula = Dis (Pred ("P", [Var "a"]), Pred ("Q", [Var "x"]))
        let expected = Dis (Pred ("P", [Var "a"]), Pred ("Q", [Var "b"]))
        let term = Var "b"
        let v    = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test13 () =
        let formula = Eq (Var "x", Var "z")
        let expected = Eq (Var "b", Var "z")
        let term = Var "b"
        let v    = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test14 () =
        let formula = Eq (Fun ("f", [Var "x"]), Var "z")
        let expected = Eq (Fun ("f", [Var "y"]), Var "z")
        let term = Var "y"
        let v    = "x"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test15 () =
        let formula = Con (All (("x", Unit), Pred ("P", [Var "x"])), Pred ("Q", [Var "y"]))
        let expected = Con (All (("x", Unit), Pred ("P", [Var "x"])), Pred ("Q", [Var "z"]))
        let term = Var "z"
        let v    = "y"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test16 () =
        let formula = All (("x", Unit), Pred ("P", [Var "y"; Var "x"]))
        let expected = All (("x'", Unit), Pred ("P", [Var "x"; Var "x'"]))
        let term = Var "x"
        let v    = "y"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test17 () =
        let formula = Exi (("x", Unit), Exi (("x'", Unit), Pred ("P", [Var "y"; Var "x"; Var "x'"])))
        let expected = Exi (("x''", Unit), Exi(("x'''", Unit), Pred ("P", [Fun ("f", [Var "x" ; Var "x'"]); Var "x''"; Var "x'''"])))
        let term = Fun ("f", [Var "x" ; Var "x'"])
        let v    = "y"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)
    
    [<Test>]
    member this.Test18 () =
        let formula = All (("x", Unit), All(("x'", Unit), Pred ("P", [Var "y";Var "x";Var "x'"])))
        let expected = All (("x'", Unit), All(("x''", Unit), Pred ("P", [Fun ("f", [Var "x"]); Var "x'"; Var "x''"])))
        let term = Fun ("f", [Var "x"])
        let v    = "y"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test19 () =
        let formula = Bot
        let expected = Bot
        let term = Fun ("f", [Var "x"])
        let v    = "y"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)

    [<Test>]
    member this.Test20 () =
        let formula = Exi (("y", Unit), Pred ("P", [Var "x"]))
        let expected = Exi (("y", Unit), Pred ("P", [Var "x"]))
        let term = Var "z"
        let v = "y"
        let result = substitute term v formula
        Assert.AreEqual(expected, result)
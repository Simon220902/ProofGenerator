namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open OccursFreeIn

[<TestFixture>]
type TestOccursFreeIn () =
    [<Test>]
    member this.Test1 () =
        let formula = Pred ("P", [Var "x"])
        let test = occursFreeIn "x" formula
        Assert.True(test)
        
    [<Test>]
    member this.Test2 () =
        let formula = Pred ("P", [Var "y"])
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test3 () =
        let formula = Exi (("x", "Uni"), Pred ("P", [Var "x"]))
        let test = occursFreeIn "x" formula
        Assert.False(test)


    [<Test>]
    member this.Test4 () =
        let formula = Exi (("y", "Uni"), Pred ("P", [Var "x"]))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test5 () =
        let formula = All (("y", "Uni"), Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"])))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test6 () =
        let formula = All (("x", "Uni"), Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"])))
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test7 () =
        let formula = Dis (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"]))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test8 () =
        let formula = Dis (Pred ("P", [Var "y"]), Pred ("Q", [Var "z"]))
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test9 () =
        let formula = Neg (Pred ("P", [Var "x"]))
        let test =  occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test10 () =
        let formula = Imp (Pred ("P", [Var "x"]), Pred ("Q", [Var "y"]))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test11 () =
        let formula = Imp (Pred ("P", [Var "y"]), Pred ("Q", [Var "z"]))
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test12 () =
        let formula = Eq (Var "x", Fun ("f", [Var "y"]))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test13 () =
        let formula = Eq (Var "a", Var "b")
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test14 () =
        let formula = All (("y", "Uni"), Exi (("z", "Uni"), Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "z"]))))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test15 () =
        let formula = All (("x", "Uni"), Exi (("z", "Uni"), Con (Pred ("P", [Var "x"]), Pred ("Q", [Var "z"]))))
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test16 () =
        let formula = Exi (("z", "Uni"), Eq (Var "x", Var "z"))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test17 () =
        let formula = Exi (("x", "Uni"), Eq (Var "x", Var "y"))
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test18 () =
        let formula = Con (All (("x", "Uni"), Pred ("P", [Var "x"])), Pred ("Q", [Var "x"]))
        let test = occursFreeIn "x" formula
        Assert.True(test)

    [<Test>]
    member this.Test19 () =
        let formula = Con (All (("x", "Uni"), Pred ("P", [Var "x"])), All (("y", "Uni"), Pred ("Q", [Var "y"])))
        let test = occursFreeIn "x" formula
        Assert.False(test)

    [<Test>]
    member this.Test20 () =
        let formula = Con (Pred ("P", [Var "x"; Var "y"]), Exi (("y", "Uni"), Pred ("Q", [Var "y"])))
        let test = occursFreeIn "y" formula
        Assert.True(test)

    [<Test>]
    member this.Test21 () =
        let formula = All (("x", "Uni"), Pred ("P", [Var "x" ; Var "y"]))
        let test = occursFreeIn "y" formula
        Assert.True(test)
    
    [<Test>]
    member this.Test22 () =
        let formula = All (("x", "Uni"), Pred ("P", [Var "x"]))
        let test = occursFreeIn "x" formula
        Assert.False(test)
    
    [<Test>]
    member this.Test23 () =
        let formula = All (("x", "Uni"), Pred ("P", [Fun ("f", [Var "x"])]))
        let test = occursFreeIn "y" formula
        Assert.False(test)
    
    [<Test>]
    member this.Test24 () =
        let funF = Fun ("f", [Var "x"])
        let test = freeVarsInTerm funF
        Assert.AreEqual (Set.singleton "x", test)
    
    [<Test>]
    member this.Test25 () =
        let formula = Top
        let test = freeVars formula
        let e_set : Set<VarName> = Set.empty
        Assert.AreEqual (e_set, test)
    
    [<Test>]
    member this.Test26 () =
        let formula = Bot
        let test = freeVars formula
        let e_set : Set<VarName> = Set.empty
        Assert.AreEqual (e_set, test)

    [<Test>]
    member this.Test27 () =
        let formula = Eq (Var "x", Var "y")
        let test = freeVars formula
        let e_set : Set<VarName> = Set.ofList ["x"; "y"]
        Assert.AreEqual (e_set, test)
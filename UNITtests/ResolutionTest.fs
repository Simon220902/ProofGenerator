namespace ProofCheckerFormula.Tests

open NUnit.Framework
open ProofSyntax
open Resolution
open Skolemization
open PNF

[<TestFixture>]
type TestResolution () =
    let P = Pred ("P", [Var "x"])
    let Q = Pred ("Q", [Var "x"])
    [<Test>]
    member this.Test1 () =   
        let f = Imp (All (("x", Unit), P), Exi (("x", Unit), P))
        let neg_f_snf, result = isValid f
        // printfn "SNF_f: %s" (ppFormula neg_f_snf)
        // printfn "result: %A" result
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test2 () =   
        let f = Imp (All (("x", Unit), Imp (P, Q)), Imp (All (("x", Unit), P), All (("x", Unit), Q)))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test3 () =   
        let f = Imp (Exi (("x", Unit), P), Neg (All (("x", Unit), Neg P)))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test4 () =   
        let f = Imp (Exi (("x", Unit), P), All (("x", Unit), P))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test5 () =   
        let f = Imp (All (("x", Unit), Dis (P, Q)), Dis (All (("x", Unit), P), All (("x", Unit), Q)))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test6 () =   
        let f = Imp (All (("x", Unit), P), All (("x", Unit), Pred ("P", [Fun ("f", [Var "x"])])))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test7 () =   
        let f = Imp (All (("x", Unit), Exi (("y", Unit), Pred ("R", [Var "x"; Var "y"]))), Exi (("y", Unit), All (("x", Unit), Pred ("R", [Var "x"; Var "y"]))))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test8 () =   
        let f = Imp (Exi (("x", Unit), All (("y", Unit), Pred ("R", [Var "x"; Var "y"]))), All (("y", Unit), Exi (("x", Unit), Pred ("R", [Var "x"; Var "y"]))))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
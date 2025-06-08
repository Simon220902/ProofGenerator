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
        let f = Imp (All (("x", "Uni"), P), Exi (("x", "Uni"), P))
        let neg_f_snf, result = isValid f
        // printfn "SNF_f: %s" (ppFormula neg_f_snf)
        // printfn "result: %A" result
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test2 () =   
        let f = Imp (All (("x", "Uni"), Imp (P, Q)), Imp (All (("x", "Uni"), P), All (("x", "Uni"), Q)))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test3 () =   
        let f = Imp (Exi (("x", "Uni"), P), Neg (All (("x", "Uni"), Neg P)))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test4 () =   
        let f = Imp (Exi (("x", "Uni"), P), All (("x", "Uni"), P))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test5 () =   
        let f = Imp (All (("x", "Uni"), Dis (P, Q)), Dis (All (("x", "Uni"), P), All (("x", "Uni"), Q)))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test6 () =   
        let f = Imp (All (("x", "Uni"), P), All (("x", "Uni"), Pred ("P", [Fun ("f", [Var "x"])])))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test7 () =   
        let f = Imp (All (("x", "Uni"), Exi (("y", "Uni"), Pred ("R", [Var "x"; Var "y"]))), Exi (("y", "Uni"), All (("x", "Uni"), Pred ("R", [Var "x"; Var "y"]))))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test8 () =   
        let f = Imp (Exi (("x", "Uni"), All (("y", "Uni"), Pred ("R", [Var "x"; Var "y"]))), All (("y", "Uni"), Exi (("x", "Uni"), Pred ("R", [Var "x"; Var "y"]))))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
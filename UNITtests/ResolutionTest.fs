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
        let f = Imp (All ("x", P), Exi ("x", P))
        let neg_f_snf, result = isValid f
        // printfn "SNF_f: %s" (ppFormula neg_f_snf)
        // printfn "result: %A" result
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test2 () =   
        let f = Imp (All ("x", Imp (P, Q)), Imp (All ("x", P), All ("x", Q)))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test3 () =   
        let f = Imp (Exi ("x", P), Neg (All ("x", Neg P)))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test4 () =   
        let f = Imp (Exi ("x", P), All ("x", P))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test5 () =   
        let f = Imp (All ("x", Dis (P, Q)), Dis (All ("x", P), All ("x", Q)))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test6 () =   
        let f = Imp (All ("x", P), All ("x", Pred ("P", [Fun ("f", [Var "x"])])))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
    
    [<Test>]
    member this.Test7 () =   
        let f = Imp (All ("x", Exi ("y", Pred ("R", [Var "x"; Var "y"]))), Exi ("y", All ("x", Pred ("R", [Var "x"; Var "y"]))))
        let neg_f_snf, result = isValid f
        Assert.IsNull result
    
    [<Test>]
    member this.Test8 () =   
        let f = Imp (Exi ("x", All ("y", Pred ("R", [Var "x"; Var "y"]))), All ("y", Exi ("x", Pred ("R", [Var "x"; Var "y"]))))
        let neg_f_snf, result = isValid f
        Assert.IsNotNull result
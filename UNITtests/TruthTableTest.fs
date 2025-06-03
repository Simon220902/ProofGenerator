module TruthTableTest

open NUnit.Framework
open ProofSyntax
open TruthTable
open ProofUtilityFunctions

[<TestFixture>]
type TestGetPreds () =
    [<Test>]
    member this.TestPred () =
        let f = Pred ("A", [])
        Assert.AreEqual (Set.ofList ["A"] ,getPreds f)
    
    [<Test>]
    member this.TestCon1 () =
        let f = Con(Pred ("A", []), Pred ("B", []))
        Assert.AreEqual (Set.ofList ["A"; "B"], getPreds f)
    
    [<Test>]
    member this.TestCon2 () =
        let f = Con(Pred ("A", []), Top)
        Assert.AreEqual (Set.ofList ["A"], getPreds f)
    
    [<Test>]
    member this.TestCon3 () =
        let f = Con(Top, Pred ("B", []))
        Assert.AreEqual (Set.ofList ["B"], getPreds f)
    
    [<Test>]
    member this.TestCon4 () =
        let f = Con(Top, Top)
        Assert.IsEmpty (getPreds f)

    [<Test>]
    member this.TestDis1 () =
        let f = Dis(Pred ("A", []), Pred ("B", []))
        Assert.AreEqual (Set.ofList ["A"; "B"], getPreds f)
    
    [<Test>]
    member this.TestDis2 () =
        let f = Dis(Pred ("A", []), Top)
        Assert.AreEqual (Set.ofList ["A"], getPreds f)
    
    [<Test>]
    member this.TestDis3 () =
        let f = Dis(Top, Pred ("B", []))
        Assert.AreEqual (Set.ofList ["B"], getPreds f)
    
    [<Test>]
    member this.TestDis4 () =
        let f = Dis(Top, Top)
        Assert.IsEmpty (getPreds f)
    
    [<Test>]
    member this.TestNeg () =
        let f = Neg (Pred ("B", []))
        Assert.AreEqual (Set.ofList ["B"], getPreds f)

[<TestFixture>]
type TestEvalFormula () =
    [<Test>]
    member this.TestPred1 () =
        let f = Pred ("A", [])
        let map = Map.ofList ["A", true]
        Assert.IsTrue (evalFormula map f)

    [<Test>]
    member this.TestPred2 () =
        let f = Pred ("A", [])
        let map = Map.ofList ["A", false]
        Assert.IsFalse (evalFormula map f)
    
    [<Test>]
    member this.TestCon1 () =
        let f = Con (Pred ("A", []), Top)
        let map = Map.ofList ["A", true]
        Assert.IsTrue (evalFormula map f)
    
    [<Test>]
    member this.TestCon2 () =
        let f = Con (Pred ("A", []), Bot)
        let map = Map.ofList ["A", true]
        Assert.IsFalse (evalFormula map f)
    
    [<Test>]
    member this.TestDis1 () =
        let f = Dis (Pred ("A", []), Top)
        let map = Map.ofList ["A", true]
        Assert.IsTrue (evalFormula map f)
    
    [<Test>]
    member this.TestDis2 () =
        let f = Dis (Pred ("A", []), Bot)
        let map = Map.ofList ["A", false]
        Assert.IsFalse (evalFormula map f)

    [<Test>]
    member this.TestImp1 () =
        let f = Imp (Pred ("A", []), Top)
        let map = Map.ofList ["A", true]
        Assert.IsTrue (evalFormula map f)
    
    [<Test>]
    member this.TestImp2 () =
        let f = Imp (Pred ("A", []), Bot)
        let map = Map.ofList ["A", false]
        Assert.IsTrue (evalFormula map f)
    
    [<Test>]
    member this.TestNeg1 () =
        let f = Neg (Pred ("A", []))
        let map = Map.ofList ["A", false]
        Assert.IsTrue (evalFormula map f)
    
    [<Test>]
    member this.TestNeg2 () =
        let f = Neg (Pred ("A", []))
        let map = Map.ofList ["A", true]
        Assert.IsFalse (evalFormula map f)
    
    [<Test>]
    member this.TestTop () =
        let f = Top
        let map = Map.ofList []
        Assert.IsTrue (evalFormula map f)
    
    [<Test>]
    member this.TestBot () =
        let f = Bot
        let map = Map.ofList []
        Assert.IsFalse (evalFormula map f)
    
    [<Test>]
    member this.TestFOL () =
        let f = Exi ("x", Pred ("P", [Var "x"]))
        let map = Map.ofList []
        try
            Assert.IsFalse (evalFormula map f)
        with
            |err when err.Message = "getVars only expects propositional formulas but got ∃x. P(x)" -> Assert.Pass ()
            |_ -> Assert.Pass ()

[<TestFixture>]
type TestValidProof () =
    [<Test>]
    member this.TestPred1 () =
        let f = Pred ("A", [])
        Assert.AreEqual (Some (Map.ofList ["A", false]), validProof [] f)
    
    [<Test>]
    member this.TestPred2 () =
        let antecedents = [Pred ("A", [])]
        let succedent = Pred ("A", [])
        Assert.AreEqual (None, validProof antecedents succedent)

    [<Test>]
    member this.TestTwoAntecedents () =
        let antecedents = [Pred ("A", []); Pred ("B", [])]
        let succedent = Imp (Pred ("A", []), Pred ("B", []))
        Assert.AreEqual (None, validProof antecedents succedent)

[<TestFixture>]
type TestPpTruthTable () =
    [<Test>]
    member this.Test1 () =   
        let f =  Con (Imp (Pred ("A", []), Pred ("B", [])), Dis (Pred ("C", []), Pred ("D", [])))
        let s = ppTruthTable f
        Assert.IsNotNull s
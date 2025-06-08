namespace ProofNormalization.Tests

open System
open NUnit.Framework
open ProofSyntax
open ProofChecker
open BoxProofSyntax
open ProofNormalization

[<TestFixture>]
type TestUsingAssumption () =
    [<Test>]
    member this.TestAssumptionPositive () =
        let p = Assumption "a"
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestAssumptionNegative () =
        let p = Assumption "b"
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestConE1Positive () =
        let p = ConE1 (Assumption "a")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestConE1Negative () =
        let p = ConE1 (Assumption "b")
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestConE2Positive () =
        let p = ConE2 (Assumption "a")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestConE2Negative () =
        let p = ConE2 (Assumption "b")
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestConIPositive1 () =
        let p = ConI (Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestConIPositive2 () =
        let p = ConI (Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestConINegative () =
        let p = ConI (Assumption "a", Assumption "b")
        Assert.IsFalse (usingAssumption "c" p)
    
    [<Test>]
    member this.TestDisEPositive1 () =
        let p = DisE (Assumption "a", ("", Assumption "b"), ("", Assumption "c"))
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestDisEPositive2 () =
        let p = DisE (Assumption "a", ("", Assumption "b"), ("", Assumption "c"))
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestDisEPositive3 () =
        let p = DisE (Assumption "a", ("", Assumption "b"), ("", Assumption "c"))
        Assert.IsTrue (usingAssumption "c" p)
    
    [<Test>]
    member this.TestDisENegative () =
        let p = DisE (Assumption "a", ("", Assumption "b"), ("", Assumption "c"))
        Assert.IsFalse (usingAssumption "d" p)
    
    [<Test>]
    member this.TestDisI1Positive () =
        let p = DisI1 (Assumption "a", Top)
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestDisI1Negative () =
        let p = DisI1 (Assumption "b", Top)
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestDisI2Positive () =
        let p = DisI2 (Top, Assumption "a")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestDisI2Negative () =
        let p = DisI2 (Top, Assumption "b")
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestImpEPositive1 () =
        let p = ImpE (Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestImpEPositive2 () =
        let p = ImpE (Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestImpENegative () =
        let p = ImpE (Assumption "a", Assumption "b")
        Assert.IsFalse (usingAssumption "c" p)
    
    [<Test>]
    member this.TestImpIPositive () =
        let p = ImpI (("", Top), Assumption "a")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestImpINegative () =
        let p = ImpI (("", Top), Assumption "a")
        Assert.IsFalse (usingAssumption "b" p)

    [<Test>]
    member this.TestNegEPositive1 () =
        let p = NegE (Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestNegEPositive2 () =
        let p = NegE (Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestNegENegative () =
        let p = NegE (Assumption "a", Assumption "b")
        Assert.IsFalse (usingAssumption "c" p)
    
    [<Test>]
    member this.TestNegIPositive () =
        let p = NegI (("", Top), Assumption "a")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestNegINegative () =
        let p = NegI (("", Top), Assumption "a")
        Assert.IsFalse (usingAssumption "b" p)
    
    [<Test>]
    member this.TestBotEPositive () =
        let p = BotE (Assumption "a", Top)
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestBotENegative () =
        let p = BotE (Assumption "b", Top)
        Assert.IsFalse (usingAssumption "a" p)

    [<Test>]
    member this.TestCutPositive1 () =
        let p = Cut (Assumption "a", ("", Top, Assumption "b"))
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestCutPositive2 () =
        let p = Cut (Assumption "a", ("", Top, Assumption "b"))
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestCutNegative () =
        let p = Cut (Assumption "a", ("", Top, Assumption "b"))
        Assert.IsFalse (usingAssumption "c" p)
    
    [<Test>]
    member this.TestPBCPositive () =
        let p = PBC (("", Top), Assumption "a")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestPBCNegative () =
        let p = PBC (("", Top), Assumption "a")
        Assert.IsFalse (usingAssumption "b" p)

    [<Test>]
    member this.TestExiEPositive1 () =
        let p = ExiE ("", Assumption "a", ("", Assumption "b"))
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestExiEPositive2 () =
        let p = ExiE ("", Assumption "a", ("", Assumption "b"))
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestExiENegative () =
        let p = ExiE ("", Assumption "a", ("", Assumption "b"))
        Assert.IsFalse (usingAssumption "c" p)
    
    [<Test>]
    member this.TestExiIPositive () =
        let p = ExiI (Top, Assumption "a", Var "", "")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestExiINegative () =
        let p = ExiI (Top, Assumption "a", Var "", "")
        Assert.IsFalse (usingAssumption "b" p)
    
    [<Test>]
    member this.TestAllEPositive () =
        let p = AllE (Assumption "a", Var "")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestAllENegative () =
        let p = AllE (Assumption "a", Var "")
        Assert.IsFalse (usingAssumption "b" p)
    
    [<Test>]
    member this.TestAllIPositive () =
        let p = AllI ((("", "Uni"), Assumption "a"), "")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestAllINegative () =
        let p = AllI ((("", "Uni"), Assumption "a"), "")
        Assert.IsFalse (usingAssumption "b" p)
    
    [<Test>]
    member this.TestTopINegative () =
        let p = TopI
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestEqINegative () =
        let p = EqI (Var "")
        Assert.IsFalse (usingAssumption "a" p)
    
    [<Test>]
    member this.TestEqEPositive1 () =
        let p = EqE (("", Top), Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "a" p)
    
    [<Test>]
    member this.TestEqEPositive2 () =
        let p = EqE (("", Top), Assumption "a", Assumption "b")
        Assert.IsTrue (usingAssumption "b" p)
    
    [<Test>]
    member this.TestEqENegative () =
        let p = EqE (("", Top), Assumption "a", Assumption "b")
        Assert.IsFalse (usingAssumption "c" p)
    
[<TestFixture>]
type TestAlphaRenaming () =
    [<Test>]
    member this.TestAssumption1 () =
        let p = Assumption "a"
        Assert.AreEqual (Assumption "a", alphaRenaming Map.empty Set.empty p)

    [<Test>]
    member this.TestAssumption2 () =
        let p = Assumption "a"
        Assert.AreEqual (Assumption "b", alphaRenaming (Map.ofList ["a", "b"]) Set.empty p)
    
    [<Test>]
    member this.TestDisE_1 () =
        let p = DisE (Assumption "a", ("b", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (Assumption "a", ("b", Assumption "b"), ("c", Assumption "c"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList []) p)
    
    [<Test>]
    member this.TestDisE_2 () =
        let p = DisE (Assumption "a", ("b", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (Assumption "a", ("b'", Assumption "b'"), ("c", Assumption "c"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"]) p)
    
    [<Test>]
    member this.TestDisE_3 () =
        let p = DisE (Assumption "a", ("b", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (Assumption "a", ("b", Assumption "b"), ("c'", Assumption "c'"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["c"]) p)
    
    [<Test>]
    member this.TestDisE_4 () =
        let p = DisE (Assumption "a", ("b", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (Assumption "a", ("b'", Assumption "b'"), ("c'", Assumption "c'"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"; "c"]) p)
    
    [<Test>]
    member this.TestImpI_1 () =
        let p  = ImpI (("a", Top), Assumption "a")
        let p' = ImpI (("a", Top), Assumption "a")
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"]) p)
    
    [<Test>]
    member this.TestImpI_2 () =
        let p  = ImpI (("a", Top), Assumption "a")
        let p' = ImpI (("a'", Top), Assumption "a'")
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["a"]) p)
    
    [<Test>]
    member this.TestNegI_1 () =
        let p  = NegI (("a", Top), Assumption "a")
        let p' = NegI (("a", Top), Assumption "a")
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"]) p)
    
    [<Test>]
    member this.TestNegI_2 () =
        let p  = NegI (("a", Top), Assumption "a")
        let p' = NegI (("a'", Top), Assumption "a'")
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["a"]) p)
    
    [<Test>]
    member this.TestCut1 () =
        let p = Cut (Assumption "a", ("b", Top, Assumption "b"))
        let p' = Cut (Assumption "a'", ("b", Top, Assumption "b"))
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) (Set.ofList ["c"]) p)
    
    [<Test>]
    member this.TestCut2 () =
        let p = Cut (Assumption "a", ("b", Top, Assumption "b"))
        let p' = Cut (Assumption "a", ("b'", Top, Assumption "b'"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"]) p)
    
    [<Test>]
    member this.TestPBC_1 () =
        let p  = PBC (("a", Top), Assumption "a")
        let p' = PBC (("a", Top), Assumption "a")
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"]) p)
    
    [<Test>]
    member this.TestPBC_2 () =
        let p  = PBC (("a", Top), Assumption "a")
        let p' = PBC (("a'", Top), Assumption "a'")
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["a"]) p)
    
    [<Test>]
    member this.TestExiE_1 () =
        let p  = ExiE ("b", Assumption "a", ("x", Assumption "b"))
        let p' = ExiE ("b", Assumption "a", ("x", Assumption "b"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["a"]) p)
    
    [<Test>]
    member this.TestExiE_2 () =
        let p  = ExiE ("b", Assumption "a", ("x", Assumption "b"))
        let p' = ExiE ("b'", Assumption "a", ("x", Assumption "b'"))
        Assert.AreEqual (p', alphaRenaming Map.empty (Set.ofList ["b"]) p)
    
    [<Test>]
    member this.TestConE1_1 () =
        let p  = ConE1 (Assumption "a")
        let p' = ConE1 (Assumption "a")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestConE1_2 () =
        let p  = ConE1 (Assumption "a")
        let p' = ConE1 (Assumption "a'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestConE2_1 () =
        let p  = ConE2 (Assumption "a")
        let p' = ConE2 (Assumption "a")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestConE2_2 () =
        let p  = ConE2 (Assumption "a")
        let p' = ConE2 (Assumption "a'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestDisI1_1 () =
        let p  = DisI1 (Assumption "a", Top)
        let p' = DisI1 (Assumption "a", Top)
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestDisI1_2 () =
        let p  = DisI1 (Assumption "a", Top)
        let p' = DisI1 (Assumption "a'", Top)
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestDisI2_1 () =
        let p  = DisI2 (Top, Assumption "a")
        let p' = DisI2 (Top, Assumption "a")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestDisI2_2 () =
        let p  = DisI2 (Top, Assumption "a")
        let p' = DisI2 (Top, Assumption "a'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestConI () =
        let p  = ConI (Assumption "a", Assumption "b")
        let p' = ConI (Assumption "a'", Assumption "b'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"; "b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestImpE () =
        let p  = ImpE (Assumption "a", Assumption "b")
        let p' = ImpE (Assumption "a'", Assumption "b'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"; "b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestNegE () =
        let p  = NegE (Assumption "a", Assumption "b")
        let p' = NegE (Assumption "a'", Assumption "b'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"; "b", "b'"]) Set.empty p)
    
    [<Test>]
    member this.TestBotE () =
        let p  = BotE (Assumption "a", Top)
        let p' = BotE (Assumption "a'", Top)
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestTopI () =
        let p  = TopI
        let p' = TopI
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestExiI () =
        let p  = ExiI (Top, Assumption "a", Var "x", "x")
        let p' = ExiI (Top, Assumption "a'", Var "x", "x")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestAllE () =
        let p  = AllE (Assumption "a", Var "")
        let p' = AllE (Assumption "a'", Var "")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestAllI () =
        let p  = AllI ((("", "Uni"), Assumption "a"), "")
        let p' = AllI ((("", "Uni"), Assumption "a'"), "")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestEqI () =
        let p  = EqI (Var "a")
        let p' = EqI (Var "a")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"]) Set.empty p)
    
    [<Test>]
    member this.TestEqE () =
        let p  = EqE (("x", Top), Assumption "a", Assumption "b")
        let p' = EqE (("x", Top), Assumption "a'", Assumption "b'")
        Assert.AreEqual (p', alphaRenaming (Map.ofList ["a", "a'"; "b", "b'"]) Set.empty p)

[<TestFixture>]
type TestReplaceAssumption () =
    [<Test>]
    member this.TestAssumption () =
        let p = Assumption "a"
        let p' = TopI
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestConE1 () =
        let p = ConE1 (Assumption "a")
        let p' = ConE1 (TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestConE2 () =
        let p = ConE2 (Assumption "a")
        let p' = ConE2 (TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestConI1 () =
        let p = ConI (Assumption "a", Assumption "a")
        let p' = ConI (TopI, TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestConI2 () =
        let p = ConI (Assumption "a", Assumption "b")
        let p' = ConI (TopI, Assumption "b")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestConI3 () =
        let p = ConI (Assumption "a", Assumption "b")
        let p' = ConI (Assumption "a", TopI)
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestConI4 () =
        let p = ConI (Assumption "a", Assumption "a")
        let p' = ConI (Assumption "a", Assumption "a")
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisE_1 () =
        let p = DisE (Assumption "a", ("b", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (TopI, ("b", Assumption "b"), ("c", Assumption "c"))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestDisE_2 () =
        let p = DisE (TopI, ("b", Assumption "b"), ("b", Assumption "b"))
        let p' = DisE (TopI, ("b", Assumption "b"), ("b", Assumption "b"))
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisE_3 () =
        let p = DisE (TopI, ("a", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (TopI, ("a", TopI), ("c", Assumption "c"))
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisE_4 () =
        let p = DisE (TopI, ("b", Assumption "b"), ("c", Assumption "c"))
        let p' = DisE (TopI, ("b", Assumption "b"), ("c", Assumption "c"))
        Assert.AreEqual (p', replaceAssumption "c" TopI p)
    
    [<Test>]
    member this.TestDisE_5 () =
        let p = DisE (TopI, ("b", Assumption "b"), ("a", Assumption "c"))
        let p' = DisE (TopI, ("b", Assumption "b"), ("a", TopI))
        Assert.AreEqual (p', replaceAssumption "c" TopI p)
    
    [<Test>]
    member this.TestDisE_6 () =
        let p = DisE (TopI, ("b", Assumption "b"), ("b", Assumption "b"))
        let p' = DisE (TopI, ("b", Assumption "b"), ("b", Assumption "b"))
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisE_7 () =
        let p = DisE (TopI, ("a", Assumption "b"), ("a", Assumption "b"))
        let p' = DisE (TopI, ("a", TopI), ("a", TopI))
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisI1_1 () =
        let p  = DisI1 (Assumption "a", Top)
        let p' = DisI1 (Assumption "a", Top)
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisI1_2 () =
        let p  = DisI1 (Assumption "a", Top)
        let p' = DisI1 (TopI, Top)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestDisI2_1 () =
        let p  = DisI2 (Top, Assumption "a")
        let p' = DisI2 (Top, Assumption "a")
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestDisI2_2 () =
        let p  = DisI2 (Top, Assumption "a")
        let p' = DisI2 (Top, TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestImpE () =
        let p  = ImpE (Assumption "a", Assumption "a")
        let p' = ImpE (TopI, TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestImpI1 () =
        let p  = ImpI (("a", Top), Assumption "a")
        let p' = ImpI (("a", Top), Assumption "a")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestImpI2 () =
        let p  = ImpI (("b", Top), Assumption "a")
        let p' = ImpI (("b", Top), TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestNegE () =
        let p  = NegE (Assumption "a", Assumption "a")
        let p' = NegE (TopI, TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestNegI1 () =
        let p  = NegI (("a", Top), Assumption "a")
        let p' = NegI (("a", Top), Assumption "a")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestNegI2 () =
        let p  = NegI (("b", Top), Assumption "a")
        let p' = NegI (("b", Top), TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestBotE_1 () =
        let p  = BotE (Assumption "a", Top)
        let p' = BotE (Assumption "a", Top)
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestBotE_2 () =
        let p  = BotE (Assumption "a", Top)
        let p' = BotE (TopI, Top)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)

    [<Test>]
    member this.TestCut1 () =
        let p  = Cut (Assumption "a", ("b", Top, Assumption "b"))
        let p' = Cut (Assumption "a", ("b", Top, Assumption "b"))
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestCut2 () =
        let p  = Cut (Assumption "a", ("b", Top, Assumption "b"))
        let p' = Cut (TopI, ("b", Top, Assumption "b"))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestCut3 () =
        let p  = Cut (Assumption "a", ("a", Top, Assumption "b"))
        let p' = Cut (Assumption "a", ("a", Top, TopI))
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestCut4 () =
        let p  = Cut (Assumption "a", ("b", Top, Assumption "a"))
        let p' = Cut (TopI, ("b", Top, TopI))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)

    [<Test>]
    member this.TestPBC1 () =
        let p  = PBC (("a", Top), Assumption "a")
        let p' = PBC (("a", Top), Assumption "a")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestPBC2 () =
        let p  = PBC (("b", Top), Assumption "a")
        let p' = PBC (("b", Top), TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)

    [<Test>]
    member this.TestExiE1 () =
        let p = ExiE ("a", Assumption "b", ("", Assumption "b"))
        let p' = ExiE ("a", Assumption "b", ("", Assumption "b"))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestExiE2 () =
        let p = ExiE ("a", Assumption "a", ("", Assumption "b"))
        let p' = ExiE ("a", TopI, ("", Assumption "b"))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestExiE3 () =
        let p = ExiE ("b", Assumption "b", ("", Assumption "a"))
        let p' = ExiE ("b", Assumption "b", ("", TopI))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestExiE4 () =
        let p = ExiE ("b", Assumption "a", ("", Assumption "a"))
        let p' = ExiE ("b", TopI, ("", TopI))
        Assert.AreEqual (p', replaceAssumption "a" TopI p)

    [<Test>]
    member this.TestExiI () =
        let p  = ExiI (Top, Assumption "a", Var "x", "x")
        let p' = ExiI (Top, TopI, Var "x", "x")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestAllE () =
        let p  = AllE (Assumption "a", Var "")
        let p' = AllE (TopI, Var "")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestAllI () =
        let p  = AllI ((("", "Uni"), Assumption "a"), "")
        let p' = AllI ((("", "Uni"), TopI), "")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestTopI () =
        let p  = TopI
        let p' = TopI
        Assert.AreEqual (p', replaceAssumption "a" TopI p)

    [<Test>]
    member this.TestEqI () =
        let p  = EqI (Var "a")
        let p' = EqI (Var "a")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestEqE1 () =
        let p  = EqE (("x", Top), Assumption "a", Assumption "b")
        let p' = EqE (("x", Top), Assumption "a", Assumption "b")
        Assert.AreEqual (p', replaceAssumption "c" TopI p)
    
    [<Test>]
    member this.TestEqE2 () =
        let p  = EqE (("x", Top), Assumption "a", Assumption "b")
        let p' = EqE (("x", Top), TopI, Assumption "b")
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
    [<Test>]
    member this.TestEqE3 () =
        let p  = EqE (("x", Top), Assumption "a", Assumption "b")
        let p' = EqE (("x", Top), Assumption "a", TopI)
        Assert.AreEqual (p', replaceAssumption "b" TopI p)
    
    [<Test>]
    member this.TestEqE4 () =
        let p  = EqE (("x", Top), Assumption "a", Assumption "a")
        let p' = EqE (("x", Top), TopI, TopI)
        Assert.AreEqual (p', replaceAssumption "a" TopI p)
    
[<TestFixture>]
type TestNormalization () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let Q_pred x = Pred ("Q", [Var x])
    let parameters : Map<VarName, Sort> = Map.empty
    let pred_fun_arities = Set.empty, Map.ofList []
    let antecedents = Map.ofList []
    let succedent = Top

    [<Test>]
    member this.Test1 () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Dis (Q, P)
        let proof = DisE (DisI2 (Q, Assumption ("Premise")), ("Assump_name", ImpE (ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name")), Assumption "Premise")), ("Assump_name", ImpE (ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name")), Assumption "Premise")))
        let normalized_proof = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        let result_unnormalized = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        let result_normalized = check true normalized_proof
        Assert.Null result_unnormalized
        Assert.Null result_normalized
    
    [<Test>]
    member this.Test2 () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Premise", P)]
        let succedent = Imp(P, Dis (Q, P))
        let proof = DisE (DisI1 (Assumption ("Premise"), Q), ("Assump_name", ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name"))), ("Assump_name", ImpI (("Assump_name", P), DisI2 (Q, Assumption "Assump_name"))))
        let normalized_proof = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        let result_unnormalized = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        let result_normalized = check true normalized_proof
        Assert.Null result_unnormalized
        Assert.Null result_normalized
    
    [<Test>]
    member this.TestFailReplaceAssumption () =
        let pred_fun_arities = Set.empty, Map.ofList [("P", (None, [])); ("Q", (None, []))]
        let antecedents = Map.ofList [("Q", P)]
        let succedent = Imp(Q, Con(P, Q))
        let proof = ImpE (ImpI (("P", P), ImpI (("Q", Q), ConI (Assumption "P", Assumption "Q"))), Assumption "Q") ///(AssumpName * Formula) * Proof
        let normalized_proof = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        let result_unnormalized = check true (pred_fun_arities, parameters, antecedents, succedent, proof)
        let result_normalized = check true normalized_proof
        Assert.Null result_unnormalized
        Assert.Null result_normalized

    [<Test>]
    member this.TestConE1_1 () =
        let proof          = ConE1 (TopI)
        let expected_proof = ConE1 (TopI)
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestConE1_2 () =
        let proof          = ConE1 (ConI (TopI, TopI))
        let expected_proof = TopI
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestConE2_1 () =
        let proof          = ConE2 (TopI)
        let expected_proof = ConE2 (TopI)
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestConE2_2 () =
        let proof          = ConE2 (ConI (TopI, TopI))
        let expected_proof = TopI
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    [<Test>]
    member this.TestConI () =
        let proof          = ConI (ConE2 (ConI (TopI, TopI)), ConE2 (ConI (TopI, TopI)))
        let expected_proof = ConI (TopI, TopI)
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    [<Test>]
    member this.TestDisE_1 () =
        let proof          = DisE (DisI1 (Assumption "c", Bot), ("a", Assumption "a"), ("b", Assumption "b"))
        let expected_proof = Assumption "c"
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestDisE_2 () =
        let proof          = DisE (DisI2 (Bot, Assumption "c"), ("a", Assumption "a"), ("b", Assumption "b"))
        let expected_proof = Assumption "c"
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestDisE_3 () =
        let proof          = DisE (Assumption "c", ("a", Assumption "a"), ("b", Assumption "b"))
        let expected_proof = DisE (Assumption "c", ("a", Assumption "a"), ("b", Assumption "b"))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestImpE_1 () =
        let proof          = ImpE (ImpI (("a", Top), TopI), TopI)
        let expected_proof = TopI
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)

    [<Test>]
    member this.TestImpE_2 () =
        let proof          = ImpE (ConE2 (ConI (TopI, TopI)), ConE2 (ConI (TopI, TopI)))
        let expected_proof = ImpE (TopI, TopI)
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestNegE_1 () =
        let proof          = NegE (Assumption "b", NegI (("a", Bot), Assumption "a"))
        let expected_proof = Assumption "b"
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)

    [<Test>]
    member this.TestNegE_2 () =
        let proof          = NegE (ConE2 (ConI (TopI, Assumption "a")), ConE2 (ConI (TopI, Assumption "b")))
        let expected_proof = NegE (Assumption "a", Assumption "b")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestBotE_1 () =
        let proof          = BotE (Assumption "a", Bot)
        let expected_proof = Assumption "a"
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestBotE_2 () =
        let proof          = BotE (ConE2 (ConI (TopI, Assumption "a")), Con (Bot, Bot))
        let expected_proof = BotE (Assumption "a", Con (Bot, Bot))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestCut () =
        let proof          = Cut (ConE2 (ConI (TopI, Assumption "a")), ("a", Bot, ConE2 (ConI (TopI, Assumption "b"))))
        let expected_proof = Cut (Assumption "a", ("a", Bot, Assumption "b"))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestPBC1 () =
        let proof          = PBC (("a", Bot), ConE2 (ConI (TopI, Assumption "b")))
        let expected_proof = PBC (("a", Bot), Assumption "b")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestPBC2 () =
        let proof          = PBC (("b", Bot), NegE (Assumption "a", Assumption "b"))
        let expected_proof = Assumption "a"
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestPBC3 () =
        let proof          = PBC (("b", Bot), NegE (Assumption "b", Assumption "b"))
        let expected_proof = PBC (("b", Bot), NegE (Assumption "b", Assumption "b"))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestPBC4 () =
        let proof          = PBC (("a", Bot), NegE (Assumption "b", Assumption "b"))
        let expected_proof = PBC (("a", Bot), NegE (Assumption "b", Assumption "b"))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestPBC5 () =
        let proof          = PBC (("a", Bot), NegE (Assumption "a", Assumption "b"))
        let expected_proof = PBC (("a", Bot), NegE (Assumption "a", Assumption "b"))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)

    [<Test>]
    member this.TestExiE () =
        let proof          = ExiE ("b", ConE2 (ConI (TopI, Assumption "a")), ("x", ConE2 (ConI (TopI, Assumption "b"))))
        let expected_proof = ExiE ("b", Assumption "a", ("x", Assumption "b"))
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestExiI () =
        let proof          = ExiI (Top, ConE2 (ConI (TopI, Assumption "b")), Var "x", "x")
        let expected_proof = ExiI (Top, Assumption "b", Var "x", "x")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestAllE () =
        let proof          = AllE (ConE2 (ConI (TopI, Assumption "b")), Var "x")
        let expected_proof = AllE (Assumption "b", Var "x")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestAllI () =
        let proof          = AllI ((("x", "Uni"), ConE2 (ConI (TopI, Assumption "b"))), "x")
        let expected_proof = AllI ((("x", "Uni"), Assumption "b"), "x")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestTopI () =
        let proof          = TopI
        let expected_proof = TopI
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestEqI () =
        let proof          = EqI (Var "x")
        let expected_proof = EqI (Var "x")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
    
    [<Test>]
    member this.TestEqE () =
        let proof          = EqE (("", Top), ConE2 (ConI (TopI, Assumption "a")), ConE2 (ConI (TopI, Assumption "b")))
        let expected_proof = EqE (("", Top), Assumption "a", Assumption "b")
        let expected = (pred_fun_arities, parameters, antecedents, succedent, expected_proof)
        let result = normalizeProof (pred_fun_arities, parameters, antecedents, succedent, proof)
        Assert.AreEqual (expected, result)
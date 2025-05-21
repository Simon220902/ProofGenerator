namespace ProofCheckerFormula.Tests

open System
open NUnit.Framework
open ProofSyntax
open PNF
open ProofChecker
open BoxProofSyntax
open ProofNormalization
open System.Threading

[<TestFixture>]
type TestRenaming () =
    let formulas = FormulaGenerator.FOL_formulas_for_testing
    static member TestCases =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCases")>]
    member this.TestRenamingEquivalenceProofs (i) = 
        let formula = formulas[i]
        let proof_to_renaming, actual_suc = toRenamedQuantifiersProof formula (Assumption "Premise")
        let proof_from_renaming, _ = fromRenamedQuantifiersProof formula (Assumption "Premise")
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]
        let antecedents_to = Map.ofList ["Premise", formula]
        let result_to_renaming   = check true (pred_fun_arities, antecedents_to, actual_suc, proof_to_renaming)
        let antecedents_from = Map.ofList ["Premise", actual_suc]
        let result_from_renaming = check true (pred_fun_arities, antecedents_from, formula, proof_from_renaming)

        Assert.IsNull(result_to_renaming)
        Assert.IsNull(result_from_renaming)

[<TestFixture>]
type TestPNF () =
    let renamed_formulas = FormulaGenerator.FOL_formulas_for_testing  |> List.map renameQuantifiers

    static member TestCases =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCases")>]
    member this.TestPNFEquivalenceProofs (i) = 
        let f_renamed = renamed_formulas[i]
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]

        let proof_to_pnf, f_pnf = toPnfProof f_renamed (Assumption "Premise")
        let antecedents_to = Map.ofList ["Premise", f_renamed]
        let result_to_pnf   = check true (pred_fun_arities, antecedents_to, f_pnf, proof_to_pnf)
       
        let proof_from_pnf, _ = fromPnfProof f_renamed (Assumption "Premise")
        let antecedents_from = Map.ofList ["Premise", f_pnf]
        let result_from_pnf = check true (pred_fun_arities, antecedents_from, f_renamed, proof_from_pnf)

        Assert.IsNull(result_to_pnf)
        Assert.IsNull(result_from_pnf)

    [<Test>]
    member this.DifficultTest () =
        let f1 = All ("a", Pred ("A", [Var "a"]))
        let f2 = Exi ("b", Pred ("B", [Var "b"]))
        let f3 = All ("c", Pred ("C", [Var "c"]))
        let f4 = Exi ("d", Pred ("D", [Var "d"]))

        let formula = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))

        let proof_to_pnf, proof_from_pnf = pnfEquvilenceProof formula false

        let result_to_pnf   = check true proof_to_pnf
        let result_from_pnf = check true proof_from_pnf

        Assert.IsNull(result_to_pnf)
        Assert.IsNull(result_from_pnf)

[<TestFixture>]
type TestPCNF () =
    let formulas = FormulaGenerator.FOL_formulas_for_testing
    let pnf_formulas = FormulaGenerator.FOL_formulas_for_testing |> List.map renameQuantifiers |> List.map toPNF

    static member TestCasesPNF =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCasesPNF")>]
    member this.TestPCNFEquivalenceProofs (i) = 
        let f_pnf = pnf_formulas[i]
        let pred_fun_arities = Map.ofList [("P", (PredType, 1)) ; ("Q", (PredType, 1))]

        let proof_to_pcnf, f_pcnf = toPcnfProof f_pnf (Assumption "Premise")
        let antecedents_to = Map.ofList ["Premise", f_pnf]
        let result_to_pcnf   = check true (pred_fun_arities, antecedents_to, f_pcnf, proof_to_pcnf)
       
        let proof_from_pcnf, _ = fromPcnfProof f_pnf (Assumption "Premise")
        let antecedents_from = Map.ofList ["Premise", f_pcnf]
        let result_from_pcnf = check true (pred_fun_arities, antecedents_from, f_pnf, proof_from_pcnf)

        Assert.IsNull(result_to_pcnf)
        Assert.IsNull(result_from_pcnf)
    
    static member TestCasesUnaltered =
        seq { for i in 0 .. 81 -> [| box i |] }
    [<TestCaseSource("TestCasesUnaltered")>]
    member this.TestPCNFEquivalenceProofsAllTheWay (i) = 
        let f = formulas[i]

        let proof_schema_to, proof_schema_from = pcnfEquvilenceProof f false

        let result_to_pcnf   = check true proof_schema_to
        let result_from_pcnf = check true proof_schema_from

        Assert.IsNull(result_to_pcnf)
        Assert.IsNull(result_from_pcnf)
    
    [<Test>]
    member this.DifficultTestAllTheWayToPCNF () =
        let f1 = All ("x", Pred ("A", [Var "x"]))
        let f2 = Exi ("x", Pred ("B", [Var "x"]))
        let f3 = All ("x", Pred ("C", [Var "x"]))
        let f4 = Exi ("x", Pred ("D", [Var "x"]))
        let formula = Imp (Neg (Dis (f1, f2)), Imp (f3, f4))
        let proof_to_pcnf, proof_from_pcnf = pcnfEquvilenceProof formula true

        let result_to_pcnf       = check true proof_to_pcnf
        let result_from_pcnf = check true proof_from_pcnf

        Assert.IsNull(result_to_pcnf)
        Assert.IsNull(result_from_pcnf)
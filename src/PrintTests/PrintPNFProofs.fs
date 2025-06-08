module PrintPNFProofs

open ProofSyntax
open PNF

let PNFFormulaTranslator () =
    // Introduction to mathematical logic, example 1. from p. 107
    printfn "Examples from Introduction to mathematical logic"
    let example1 =
        printfn "Example 1"
        let f = All (("x", "Uni"), Imp (
                            Pred ("A11", [Var "x"]),
                            All (("y", "Uni"), Imp (
                                        Pred ("A22", [Var "x"; Var "y"]),
                                        All (("z", "Uni"), Neg (
                                                        Pred ("A23", [Var "y"; Var "z"])
                                                    )
                                            )
                                        )
                                )
                            )
                    )
        printfn "NON-PNF: %s" (ppFormula f)
        let f_pnf, _, _ = toPNF f
        printfn "PNF: %s" (ppFormula f_pnf)
    let example2 =
        printfn "Example 2"
        let f = Imp (Pred ("A21", [Var "x"; Var "y"]), Exi (("y", "Uni"), Imp (Pred ("A11", [Var "y"]), Imp(Exi (("x", "Uni"), Pred ("A11", [Var "x"])) , Pred ("A12", [Var "y"])))))
        printfn "NON-PNF: %s" (ppFormula f)
        let f_pnf, _, _ = toPNF f
        printfn "PNF: %s" (ppFormula f_pnf)
    let exercise1 =
        printfn "Exercise 1"
        let f = Imp (All (("x", "Uni"), Imp (Pred ("A11", [Var "x"]), Pred ("A21", [Var "x"; Var "y"]))), Imp (Exi (("y", "Uni"), Pred ("A11", [Var "y"])), Exi (("z", "Uni"), Pred ("A21", [Var "y";Var "z"]))))
        printfn "NON-PNF: %s" (ppFormula f)
        let f_pnf, _, _ = toPNF f
        printfn "PNF: %s" (ppFormula f_pnf)
    let exercise2 =
        printfn "Exercise 2"
        let f = Imp(Exi(("x", "Uni"), Pred ("A12", [Var "x"; Var "y"])), Imp(Pred ("A11", [Var "x"]), Neg (Exi(("u", "Uni"), Pred ("A12", [Var "x"; Var "u"])))))
        printfn "NON-PNF: %s" (ppFormula f)
        let f_pnf, _, _ = toPNF f
        printfn "PNF: %s" (ppFormula f_pnf)
    ()
module PrintTruthTables

open ProofSyntax
open TruthTable


let printTruthTables () =
    let printFormulaTruthTable f =
        printfn "Truth table for formula %s" (ppFormula f)
        let tt = getTruthTable f
        printfn "%s" (ppTruthTable tt)
    
    let printSequentTruthTable (a, s) =
        printfn "Truth table for sequent %s |- %s" (ppFormula a) (ppFormula s)
        printfn "Truth table for antecedent:\n%s" (getTruthTable a |> ppTruthTable)
        printfn "Truth table for succedent:\n%s" (getTruthTable s |> ppTruthTable)
        printfn "WAS VALID? %b" (validProof [a] s)


    let top_imp_top =
        let formula = Imp (Top, Top)
        printFormulaTruthTable formula

    let stuck_sequent1 =
        let P = Pred ("P", [])
        let Q = Pred ("Q", [])
        let a = Con (Imp (Top, Top), Imp (Top, P))
        let s = Dis (Neg (Q), Con (P, Q))
        printSequentTruthTable (a,s)
    //(⊤ → ⊤) ∧ (⊤ → P) |- P ∧ Q ∨ ¬Q
    //(⊤ → ⊤) ∧ (⊤ → P) |- Q ∧ P ∨ (Q → ⊥)
    //(⊤ → ⊤) ∧ (⊤ → P)         |- (P ∧ Q) ∨ (Q → ⊥)

    // (⊤ → ⊤) ∧ (⊤ → P)         |- Q ∧ P ∨ (Q → ⊥)
    // (⊤ → ⊤) ∧ (⊤ → P)         |- ¬Q ∨ Q ∧ P
    
    // let stuck_sequent2 =
    //     let P = Pred ("P", [])
    //     let Q = Pred ("Q", [])
    //     let a = Con (Imp (Top, Top), Imp (Top, P))
    //     let s = Con (PDis (Neg (Q), P), Q)
    //     printSequentTruthTable (a,s)
    ()
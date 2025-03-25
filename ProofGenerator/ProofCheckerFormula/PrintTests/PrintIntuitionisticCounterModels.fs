module PrintIntuitionisticCounterModels

open ProofSyntax
open IntuitionisticCounterModels
open TruthTable


let printIntuitionisticCounterModels () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    // let peirces_law =
    //     let prem = Top
    //     let succedent = Imp(Imp(Imp(P, Q), P), P)
    //     let name = sprintf "Peirces Law (%s)" (ppSequent (Map.ofList [("", prem)]) succedent)
    //     let gamma = [Top]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: %b" (checkFormulaInWorld (first_w, worlds, relations) succedent)
    // let failing_formula_check =
    //     // ¬B → ⊤ → B ⊢ (B → A) → ⊤ → B
    //     let antecedent = replaceNegationWithImplicationBot (Imp (Neg P, Imp (Top, P)))
    //     let succedent = replaceNegationWithImplicationBot (Imp(Imp (P, Q), Imp (Top, P)))
    //     let name = sprintf "Failing_formula_check (%s)" (ppSequent (Map.ofList [("", antecedent)]) succedent)
    //     let gamma = [antecedent]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)


    let failing_formula_check2 =
        //(A → ⊥) → ⊤ ∧ ⊥ ⊢ (A → B) → ⊤ ∧ A
        let antecedent = replaceNegationWithImplicationBot (Imp (Imp (P, Bot), Con (Top, Bot)))
        let succedent = replaceNegationWithImplicationBot (Imp (Imp (P, Q), Con (Top, P)))
        let name = sprintf "Failing_formula_check2 (%s)" (ppSequent (Map.ofList [("", antecedent)]) succedent)
        let gamma = [antecedent]
        let delta = [succedent]
        let disproof = (disprove (gamma, delta)) |> Option.get
        let (first_w, worlds, relations) = makeCounterModel disproof
        printfn "Disproof of %s: %A" name disproof
        printfn "Valid proof:%b" (validProof gamma succedent)
        printfn "Models: %A" (first_w, worlds, relations)
        printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)
    // let failing_formula_check3 =
    //     //(A → ⊥) → ⊤ ∧ ⊥ ⊢ (A → B) → ⊤ ∧ A
    //     //~~A ⊢ (A → B) → ⊤ ∧ A

    //     let antecedent = replaceNegationWithImplicationBot (Neg (Neg P)) //(Imp (Imp (P, Bot), Con (Top, Bot)))
    //     let succedent = replaceNegationWithImplicationBot (Imp (Imp (P, Q), P))
    //     let name = sprintf "Failing_formula_check2 (%s)" (ppSequent (Map.ofList [("", antecedent)]) succedent)
    //     let gamma = [antecedent]
    //     let delta = [succedent]
    //     let disproof = (disprove (gamma, delta)) |> Option.get
    //     let (first_w, worlds, relations) = makeCounterModel disproof
    //     printfn "Disproof of %s: %A" name disproof
    //     printfn "Valid proof:%b" (validProof gamma succedent)
    //     printfn "Models: %A" (first_w, worlds, relations)
    //     printfn "Holds in counter-model: Antecedent=%b | Succedent=%b" (checkFormulaInWorld (first_w, worlds, relations) antecedent) (checkFormulaInWorld (first_w, worlds, relations) succedent)


    // let found_failing_formula1 =
    //     //⊤ ⊢ ⊥ ∨ ⊥
    //     let prem = Top
    //     let succedent = Dis (Bot, Bot)
    //     let name = sprintf "Sequent %s" (ppSequent (Map.ofList [("", prem)]) succedent)
    //     let gamma = [prem]
    //     let delta = [succedent]
    //     printfn "Disproof of %s: %A" name (disprove (gamma, delta))

    // let found_failing_formula2 =
    //     //⊤ ⊢ ((⊥ → ⊥) → ⊥ → ⊥) → ((⊥ → ⊥) → ⊥)
    //     let prem = Top
    //     let top = Imp (Bot, Bot)
    //     let succedent = Imp (Imp (top, top), Imp (top, Bot))
    //     let name = sprintf "Sequent %s" (ppSequent (Map.ofList [("", prem)]) succedent)
    //     let gamma = [prem]
    //     let delta = [succedent]
    //     printfn "Disproof of %s: %A" name (disprove (gamma, delta))
    
    ()
(*
System.AggregateException: One or more errors occurred.
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ A ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ ⊥ ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ B ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (B → ⊥) ∨ (⊥ → ⊥) ∧ ⊥)
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ B ∨ (B → ⊥))
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (B → ⊥) ∨ (⊥ → ⊥) ∧ A)
(Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ ⊥ ∧ (⊥ → ⊥) ∨ (B → ⊥))



Classically valid: Could not find counter model for ¬(⊤ → B) ⊢ (⊥ → ⊥) ∧ ⊥ ∨ (B → ⊥)
*)
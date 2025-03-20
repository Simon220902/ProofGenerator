module PrintIntuitionisticCounterModels

open ProofSyntax
open IntuitionisticCounterModels

let printIntuitionisticCounterModels () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let peirces_law =
        let name = "Peirces Law"
        let gamma = [Top]
        let delta = [Imp(Imp(Imp(P, Q), P), P)]
        printfn "Disproof of %s: %A" name (disprove (gamma, delta))
    let found_failing_formula1 =
        //⊤ ⊢ ⊥ ∨ ⊥
        let prem = Top
        let succedent = Dis (Bot, Bot)
        let name = sprintf "Sequent %s" (ppSequent (Map.ofList [("", prem)]) succedent)
        let gamma = [prem]
        let delta = [succedent]
        printfn "Disproof of %s: %A" name (disprove (gamma, delta))

    let found_failing_formula2 =
        //⊤ ⊢ ((⊥ → ⊥) → ⊥ → ⊥) → ((⊥ → ⊥) → ⊥)
        let prem = Top
        let top = Imp (Bot, Bot)
        let succedent = Imp (Imp (top, top), Imp (top, Bot))
        let name = sprintf "Sequent %s" (ppSequent (Map.ofList [("", prem)]) succedent)
        let gamma = [prem]
        let delta = [succedent]
        printfn "Disproof of %s: %A" name (disprove (gamma, delta))
    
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
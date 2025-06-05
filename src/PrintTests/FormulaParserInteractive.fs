module FormulaParserInteractive

open System
open ParseFormula
open ParseSequent
open ProofSyntax

let simpleInteractive () =
    let mutable keep_running = true
    while keep_running do
        printf "Formula: "
        let formula_inp = Console.ReadLine()
        if formula_inp = "" then keep_running <- false
        else
            match parseFormula formula_inp with
            | Some formula ->
                printfn "Pretty printed formula: %s" (ppFormula formula)
                printfn "Formula abstract syntax tree: %A" formula
            | None -> printfn "Could not parse formula: %s" formula_inp
            
// let simpleProofInteractive () =
//     let mutable keep_running = true
//     while keep_running do
//         printf "Sequent: "
//         let sequent_inp = Console.ReadLine()
//         if sequent_inp = "" then keep_running <- false
//         else
//             try
//                 let (antecedents_formulas, succedent) = parseSequent sequent_inp
//                 let antecedents = 
//                 printfn "Pretty printed formula: %s" (ppFormula formula)
//                 printfn "Formula abstract syntax tree: %A" formula
//             with
//             | _ -> printfn "Could not parse formula: %s" formula_inp
            



(*
Weird stuff:
Formula: a /\ b \/ c
Pretty printed formula: a ∧ b ∨ c
Formula abstract syntax tree: Dis (Con (Pred ("a", []), Pred ("b", [])), Pred ("c", []))

Consider 

*)
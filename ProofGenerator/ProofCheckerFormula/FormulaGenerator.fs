module FormulaGenerator

open System
open ProofSyntax

let rng = Random()

let pickRandomFromList lst (rng : Random) =
    let length = List.length lst - 1
    let index = rng.Next(0, length)
    lst[index]

let generateRandomFormula (rng : Random) terms preds var_names max_depth first_order = 
    let pick lst = pickRandomFromList lst rng
    let rec gen max_depth =
        if max_depth < 1 then
            let con_id = if first_order then rng.Next(0, 70) else rng.Next(0, 50)
            match con_id with
            | _ when con_id < 10 -> Top 
            | _ when con_id < 20  -> Bot
            | _ when con_id < 50 -> pick preds
            | _ -> Eq  (pick terms, pick terms)
        else 
            let max_depth1' = rng.Next(1, max_depth+1) - 1
            let max_depth2' = rng.Next(1, max_depth+1) - 1
            let con_id = if first_order then rng.Next(1, 7) else rng.Next(1, 5)
            match con_id with
            | 1 -> Neg (gen max_depth1')
            | 2 -> Con (gen max_depth1', gen max_depth2')
            | 3 -> Dis (gen max_depth1', gen max_depth2')
            | 4 -> Imp (gen max_depth1', gen max_depth2')
            | 5 -> All (pick var_names, gen max_depth1')
            | _  -> Exi (pick var_names, gen max_depth1')

    gen max_depth

let generatorMediumFormula () =
    let rng = Random()
    let terms = [Var "a"; Var "b"; Var "c"; Var "d"; Var "e"; Var "f"]
    let preds = [Pred ("P", []); Pred ("Q", []); Pred ("R", []); Pred ("S", []); Pred ("T", []); Pred ("U", [])]
    let var_names = ["x"; "y"; "z"; "t"; "u"]
    let max_depth = 8
    generateRandomFormula rng terms preds var_names max_depth false
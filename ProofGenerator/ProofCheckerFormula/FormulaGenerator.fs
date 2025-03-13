module FormulaGenerator

open System
open ProofSyntax
open TruthTable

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
            | _ when con_id < 5 -> Top 
            | _ when con_id < 10  -> Bot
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

let generatorSmallFormula () =
    let rng = Random()
    let terms = [Var "a"; Var "b"; Var "c"; Var "d"; Var "e"; Var "f"]
    let preds = [Pred ("P", []); Pred ("Q", []); Pred ("R", [])]
    let var_names = ["x"; "y"; "z"; "t"; "u"]
    let max_depth = 4
    generateRandomFormula rng terms preds var_names max_depth false

let generateNValidFormulas generator n =
    let rec generateNValidFormulasHelper n' (lst : Formula list) =
        if lst.Length = n' then lst
        else
            let f = generator ()
            if validTruthTable (getTruthTable f) then generateNValidFormulasHelper (n'-1) (f::lst)
            else generateNValidFormulasHelper n' lst
    generateNValidFormulasHelper n []

let genNValidMediumFormula = generateNValidFormulas generatorMediumFormula

let genNValidSmallFormula = generateNValidFormulas generatorSmallFormula

let generateAllSequents depth predicates =
    let rec fh depth =
        if depth < 1 then Map.empty
        elif depth = 1 then
            Map.add 1 (Top::Bot::predicates) Map.empty
        else
            let map = fh (depth - 1)
            let depth_minus_1_formulas = Map.find (depth - 1) map
            let all_formulas = Map.toList map |> List.collect snd
            let depth_formulas =
                List.collect (fun formula1 -> 
                    List.map (fun formula2 ->
                        Con(formula1, formula2)
                    ) all_formulas
                    @
                    List.map (fun formula2 ->
                        Con(formula2, formula1)
                    ) all_formulas
                ) depth_minus_1_formulas
                @
                List.collect (fun formula1 -> 
                    List.map (fun formula2 ->
                        Dis(formula1, formula2)
                    ) all_formulas
                    @
                    List.map (fun formula2 ->
                        Dis(formula2, formula1)
                    ) all_formulas
                ) depth_minus_1_formulas
                @
                List.collect (fun formula1 -> 
                    List.map (fun formula2 ->
                        Imp(formula1, formula2)
                    ) all_formulas
                    @
                    List.map (fun formula2 ->
                        Imp(formula2, formula1)
                    ) all_formulas
                ) depth_minus_1_formulas
                @
                List.map (fun formula1 -> 
                    Neg formula1
                ) depth_minus_1_formulas
            Map.add depth (depth_formulas |> List.distinct) map
    let map = fh depth
    let formulas = Map.toList map |> List.collect snd |> List.distinct
    // let (invalid_formulas, valid_formulas) = 
    //     List.foldBack (fun f (invalids, valids) ->
    //         if validFormula f then
    //             (invalids, f::valids)
    //         else 
    //             (f::invalids, valids)
    //     ) formulas ([],[])

    // let formula_pairs = 
    //     List.collect (fun f1 -> List.map (fun f2 -> ([f1], f2)) formulas) formulas

    // (List.filter (fun (antecedent, succedent) ->
    //     validProof antecedent succedent
    // ) formula_pairs)
    // @ List.map (fun elm -> ([], elm)) valid_formulas
    List.collect (fun f1 -> List.map (fun f2 -> ([f1], f2)) formulas) formulas

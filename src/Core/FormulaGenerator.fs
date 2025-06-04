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
    let var_names = ["x"; "y"; "z"; "t"; "u"] |> List.map (fun x -> x, Unit)
    let max_depth = 8
    generateRandomFormula rng terms preds var_names max_depth false

let generatorSmallFormula () =
    let rng = Random()
    let terms = [Var "a"; Var "b"; Var "c"; Var "d"; Var "e"; Var "f"]
    let preds = [Pred ("P", []); Pred ("Q", []); Pred ("R", [])]
    let var_names = ["x"; "y"; "z"; "t"; "u"] |> List.map (fun x -> x, Unit)
    let max_depth = 4
    generateRandomFormula rng terms preds var_names max_depth false

let generateNValidFormulas generator n =
    let rec generateNValidFormulasHelper n' (lst : Formula list) =
        if lst.Length = n' then lst
        else
            let f = generator ()
            if validFormulaUsingTruthTable f |> Option.isNone then generateNValidFormulasHelper (n'-1) (f::lst)
            else generateNValidFormulasHelper n' lst
    generateNValidFormulasHelper n []

let genNValidMediumFormula = generateNValidFormulas generatorMediumFormula

let genNValidSmallFormula = generateNValidFormulas generatorSmallFormula

let generateAllFormulas depth predicates =
    let rec fh depth =
        if depth < 1 then Map.empty
        elif depth = 1 then
            Map.add 1 (Top::Bot::predicates) Map.empty
        else
            let map = fh (depth - 1)
            let depth_minus_1_formulas = Map.find (depth - 1) map
            let all_formulas = Map.toList map |> List.collect snd
            let connectors = [Con; Dis; Imp]
            let depth_formulas =
                List.collect (fun connector -> 
                    List.collect (fun f1 -> 
                        List.collect (fun f2 -> 
                            [connector(f1, f2);connector(f2, f1)]
                        ) all_formulas
                    ) depth_minus_1_formulas
                ) connectors
                @
                List.map (fun formula1 -> 
                    Neg formula1
                ) depth_minus_1_formulas
            Map.add depth (depth_formulas |> List.distinct) map
    let map = fh depth
    Map.toList map |> List.collect snd |> List.distinct
let generateAllSequents depth predicates =
    let formulas = generateAllFormulas depth predicates
    List.collect (fun f1 -> List.map (fun f2 -> ([f1], f2)) formulas) formulas

type FormulaSize = int
let generateAllFormulasOfSize size predicates =
    // m assumes that all size-1 formulas are already generated
    let makeConFormulas m size (con : Formula * Formula -> Formula) : Formula list = 
        List.collect (fun i ->
            let f1_size = (size-2)-i
            let f2_size = i+1
            List.collect (fun f1 ->
                List.map (fun f2 -> con (f1, f2)) (Map.find f2_size m)
            ) (Map.find f1_size m)
        ) (List.init (size-2) id)
    
    let rec generateAllFormulasHelper m size predicates : Map<FormulaSize,(Formula list)> =
        if size = 1 then Map.add 1 (Top::Bot::predicates) m
        else
            let m' = generateAllFormulasHelper m (size-1) predicates
            let formulas_of_size =
                // ~
                List.map Neg (Map.find (size-1) m')
                @ if size > 2 then
                // \/
                    makeConFormulas m' size Con
                    // /\
                    @ makeConFormulas m' size Dis
                    // ->
                    @ makeConFormulas m' size Imp
                    else []
            Map.add size formulas_of_size m'
    generateAllFormulasHelper Map.empty size predicates |> Map.toList |> List.collect snd

let generateAllSequentsOfSize size predicates =
    let formulas = generateAllFormulasOfSize size predicates
    List.collect (fun f1 -> List.map (fun f2 -> ([f1], f2)) formulas) formulas

let rec generateFormulaForInfiniteCrip depth =
    let ABot = Imp(Pred("A", []), Bot)
    if depth = 0 then 
        Imp(ABot, Top)
    else
        let recF = generateFormulaForInfiniteCrip (depth - 1)
        Con(Imp(ABot, Top), (Imp(Imp(recF, ABot), Top)))


let generateRandomPropositionalFormulaOfSize size number_of_preds : Formula =
    let pick lst = pickRandomFromList lst rng
    let predicate_names = [ for c in 'A' .. 'Z' -> string c ]
    let preds = 
        List.map (fun name -> Pred (name, [])) predicate_names
        |> List.take number_of_preds
    let rec gen size_left =
        if size_left = 1 then
            let con_id = rng.Next(0, 100)
            match con_id with
            | _ when con_id < 10  -> Top 
            | _ when con_id < 20  -> Bot
            | _ -> pick preds
        elif size_left = 2 then Neg (gen 1)
        else 
            let size_left = size_left - 1
            let size_left1' = rng.Next(1, size_left - 1)
            let size_left2' = size_left - size_left1'
            let con_id = rng.Next(1, 4)
            match con_id with
            | 1 -> Con (gen size_left1', gen size_left2')
            | 2 -> Dis (gen size_left1', gen size_left2')
            | _ -> Imp (gen size_left1', gen size_left2')
    gen size


let FOL_formulas_for_testing = 
    let P = Pred ("P", [Var "x"])
    let Q = Pred ("Q", [Var "x"])
    let AllP = All (("x", Unit), P)
    let AllQ = All (("x", Unit), Q)
    let ExiP = Exi (("x", Unit), P)
    let ExiQ = Exi (("x", Unit), Q)
    [Neg AllP; Imp (AllP, AllQ); Con (AllP, AllQ); Dis (AllP, AllQ);
    Neg ExiP; Imp (ExiP, ExiQ); Con (ExiP, ExiQ); Dis (ExiP, ExiQ);
    Imp (AllP, ExiQ); Con (AllP, ExiQ); Dis (AllP, ExiQ);
    Imp (ExiP, AllQ); Con (ExiP, AllQ); Dis (ExiP, AllQ);
    Neg (Neg AllP); Neg (Imp (AllP, AllQ)); Neg (Con (AllP, AllQ)); Neg (Dis (AllP, AllQ));
    Neg (Neg ExiP); Neg (Imp (ExiP, ExiQ)); Neg (Con (ExiP, ExiQ)); Neg (Dis (ExiP, ExiQ));
    Neg (Imp (AllP, ExiQ)); Neg (Con (AllP, ExiQ)); Neg (Dis (AllP, ExiQ));
    Neg (Imp (ExiP, AllQ)); Neg (Con (ExiP, AllQ)); Neg (Dis (ExiP, AllQ));
    Imp (Neg AllP, AllQ); Con (Neg AllP, AllQ); Dis (Neg AllP, AllQ);
    Imp (Neg ExiP, ExiQ); Con (Neg ExiP, ExiQ); Dis (Neg ExiP, ExiQ);
    Imp (Neg AllP, ExiQ); Con (Neg AllP, ExiQ); Dis (Neg AllP, ExiQ);
    Imp (Neg ExiP, AllQ); Con (Neg ExiP, AllQ); Dis (Neg ExiP, AllQ);
    Imp (AllP, Neg AllQ); Con (AllP, Neg AllQ); Dis (AllP, Neg AllQ);
    Imp (ExiP, Neg ExiQ); Con (ExiP, Neg ExiQ); Dis (ExiP, Neg ExiQ);
    Imp (AllP, Neg ExiQ); Con (AllP, Neg ExiQ); Dis (AllP, Neg ExiQ);
    Imp (ExiP, Neg AllQ); Con (ExiP, Neg AllQ); Dis (ExiP, Neg AllQ);
    Imp (Neg AllP, Neg AllQ); Con (Neg AllP, Neg AllQ); Dis (Neg AllP, Neg AllQ);
    Imp (Neg ExiP, Neg ExiQ); Con (Neg ExiP, Neg ExiQ); Dis (Neg ExiP, Neg ExiQ);
    Imp (Neg AllP, Neg ExiQ); Con (Neg AllP, Neg ExiQ); Dis (Neg AllP, Neg ExiQ);
    Imp (Neg ExiP, Neg AllQ); Con (Neg ExiP, Neg AllQ); Dis (Neg ExiP, Neg AllQ);
    Imp (Con(AllP, ExiQ), P); Imp (Dis(AllP, ExiQ), P); Imp (Imp(AllP, ExiQ), P);
    Imp (Q, Con(AllP, ExiQ)); Imp (Q, Dis(AllP, ExiQ)); Imp (Q, Imp(AllP, ExiQ));
    Con (Con(AllP, ExiQ), P); Con (Dis(AllP, ExiQ), P); Con (Imp(AllP, ExiQ), P);
    Con (Q, Con(AllP, ExiQ)); Con (Q, Dis(AllP, ExiQ)); Con (Q, Imp(AllP, ExiQ));
    Dis (Con(AllP, ExiQ), P); Dis (Dis(AllP, ExiQ), P); Dis (Imp(AllP, ExiQ), P);
    Dis (Q, Con(AllP, ExiQ)); Dis (Q, Dis(AllP, ExiQ)); Dis (Q, Imp(AllP, ExiQ))]
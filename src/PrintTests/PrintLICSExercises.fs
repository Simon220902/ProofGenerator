module PrintLICSExercises

open ProofSyntax
open ProofUtilityFunctions
open ProofChecker
open InversionDerivation
open BoxProofSyntax
open ProofNormalization
open TruthTable
open CNF
open PNF

(*
Interesting observations:
Exercise 1.2.3(j1) & (j2):
When we clearly have an absurdity in the antecedents: ¬(R ∨ S → Q) ∧ (R ∨ S → Q) ⊢ (P → Q) ∧ ¬(P → Q)
Then we don't use negI/botE very efficiently.

Exercises that are technically solvable using functions etc. from our implementation, but would require a bit of knowledge about the codebase:
Exercise 1.3: Through our parser, it would be "simple" to draw the corresponding parse trees, if one know how to translate from the linear representation and then back.
Exercise 1.5.8: We have implemented IMPL_FREE which is what this task is about.
Exercise 2.2.1: If one made a pred_fun_arity and then used check consistency.
Exercise 2.2.3/4/5: If one made a pred_fun_arity and then used check consistency and some of the other functions in our proof checker.

Could probably also solve 2.3.4, 2.3.6 () 
*)

let printValuation valuation formula = 
    printf "When "
    let s =
        Map.toList valuation
        |> List.map (fun (pred_name, b) ->
            sprintf "%s is %b" pred_name b
        ) 
        |> String.concat ", "
    if evalFormula valuation formula then
        printfn "%s then %s does hold\n" s (ppFormula formula)
    else 
        printfn "%s then %s does not hold\n" s (ppFormula formula)

let printClassicCounter counter antecedents succedent = 
    printf "When "
    let s =
        Map.toList counter
        |> List.map (fun (pred_name, b) ->
            sprintf "%s is %b" pred_name b
        ) 
        |> String.concat ", "
    printfn "%s then %s does not hold\n" s (ppSequent antecedents succedent)

let proveCheckAndPrint exercise_name pred_fun_arities parameters antecedents succedent =
    let validProof antecedents succedent : Option<ClassicCounterProof> =
        let rec leftSide (antecedents : Formula List) : Formula option = 
            match antecedents with
            | [] -> None
            | f1::rst -> 
                match leftSide rst with
                | Some f2 -> Some (Con(f1, f2))
                | None -> Some f1
        match leftSide antecedents with
        | Some left_side -> Imp (left_side, succedent)
        | None -> succedent
        |> validFormulaUsingTruthTable
    let assump_antecedent = List.mapi (fun i f -> (sprintf "premise_%i" i, f)) antecedents
    let assumptions = Map.ofList assump_antecedent
    let proof_refs = assump_antecedent |> List.map (fun (n, f) -> (f, Assumption n)) |> Map.ofList
    printfn "Exercise %s:" exercise_name
    match iterativeDeepeningWithProof 1000 proof_refs succedent with
    | Some proof ->
        let proof_schema = (pred_fun_arities, parameters, assumptions, succedent, proof) |> normalizeProof
        printfn "%s" (ppSequent assumptions succedent)
        printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
        check false proof_schema
    | None -> 
        match iterativeDeepeningWithProofClassical 1000 proof_refs succedent with
        | Some proof ->
            let proof_schema = (pred_fun_arities, parameters, assumptions, succedent, proof) |> normalizeProof
            printfn "%s" (ppSequent assumptions succedent)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        | None -> 
            printfn "%s is not valid" (ppSequent assumptions succedent)
            let classical_counter_proof_opt = validProof antecedents succedent
            match classical_counter_proof_opt with
            | Some classical_counter_proof ->
                printClassicCounter classical_counter_proof assumptions succedent
            | None -> failwithf "Found no proof and no counter proof of %s" (ppSequent assumptions succedent)
let PrintLICSExercises () =
    let P = Pred ("P", [])
    let Q = Pred ("Q", [])
    let R = Pred ("R", [])
    let S = Pred ("S", [])
    let T = Pred ("T", [])
    let C = Pred ("C", [])
    let N = Pred ("N", [])
    let H = Pred ("H", [])
    let parameters = Map.empty

    let pred_fun_arities = Map.ofList [("P", (None, []));("Q", (None, []));("R", (None, []));("S", (None, []));("T", (None, []));("C", (None, []));("N", (None, []));("H", (None, []))]
    
    let Exercises1_2_1 =
        let Exercise1_2_1_a =
            let antecedents = [Con (Con (P, Q), R); Con (S, T)]
            let succedent = Con (Q, S)
            proveCheckAndPrint "1.2.1(a)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_b =
            let antecedents = [Con (P, Q)]
            let succedent = Con (Q, P)
            proveCheckAndPrint "1.2.1(b)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_c =
            let antecedents = [Con (Con (P, Q), R)]
            let succedent = Con (P, Con (Q, R))
            proveCheckAndPrint "1.2.1(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_d =
            let antecedents = [Imp (P, Imp (P, Q)); P]
            let succedent = Q
            proveCheckAndPrint "1.2.1(d)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_e =
            let antecedents = [Imp (Q, Imp (P, R)); Neg R; Q]
            let succedent = Neg P
            proveCheckAndPrint "1.2.1(e)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_f =
            let antecedents = []
            let succedent = Imp (Con (P, Q), P)
            proveCheckAndPrint "1.2.1(f)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_g =
            let antecedents = [P]
            let succedent = Imp (Q, Con (P, Q))
            proveCheckAndPrint "1.2.1(g)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_h =
            let antecedents = [P]
            let succedent = Imp (Imp (P, Q), Q)
            proveCheckAndPrint "1.2.1(h)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_i =
            let antecedents = [Con (Imp (P, R), Imp (Q, R))]
            let succedent = Imp (Con (P, Q), R)
            proveCheckAndPrint "1.2.1(i)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_j =
            let antecedents = [Imp (Q, R)]
            let succedent = Imp (Imp (P, Q), Imp (P, R))
            proveCheckAndPrint "1.2.1(j)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_k =
            let antecedents = [Imp (P, Imp (Q, R)); Imp (P, Q)]
            let succedent = Imp (P, R)
            proveCheckAndPrint "1.2.1(k)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_l =
            let antecedents = [Imp (P, Q); Imp (R,S)]
            let succedent = Imp (Dis (P, R), Dis (Q, S))
            proveCheckAndPrint "1.2.1(l)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_m =
            let antecedents = [Dis (P, Q)]
            let succedent = Imp (R, Con (Dis (P, Q), R))
            proveCheckAndPrint "1.2.1(m)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_n =
            let antecedents = [Con (Dis (P, Imp (Q, P)), Q)]
            let succedent = P
            proveCheckAndPrint "1.2.1(n)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_o =
            let antecedents = [Imp (P, Q); Imp (R, S)]
            let succedent = Imp (Con (P, R), Con (Q, S))
            proveCheckAndPrint "1.2.1(o)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_p =
            let antecedents = [Imp (P, Q)]
            let succedent = Con (Imp (Con (P, Q), P), Imp (P, Con (P, Q)))
            proveCheckAndPrint "1.2.1(p)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_q =
            let antecedents = []
            let succedent = Imp (Q, Imp (P, Imp (P, Imp (Q, P))))
            proveCheckAndPrint "1.2.1(q)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_r =
            let antecedents = [Imp (P, Con (Q, R))]
            let succedent = Con (Imp (P, Q), Imp (P, R))
            proveCheckAndPrint "1.2.1(r)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_s =
            let antecedents = [Con (Imp (P, Q), Imp (P, R))]
            let succedent = Imp (P, Con (Q, R))
            proveCheckAndPrint "1.2.1(s)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_t =
            let antecedents = []
            let succedent = Imp (Imp (P, Q), Imp (Imp (R, S), Imp (Con (P, R), Con (Q, S))))
            proveCheckAndPrint "1.2.1(t)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_u =
            let antecedents = [Imp (P, Q)]
            let succedent = Imp (Neg Q, Neg P)
            proveCheckAndPrint "1.2.1(u)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_1_v =
            let antecedents = [Dis (P, Con (P, Q))]
            let succedent = P
            proveCheckAndPrint "1.2.1(v)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_w =
            let antecedents = [R; Imp (P, Imp (R, Q))]
            let succedent = Imp (P, Con (Q, R))
            proveCheckAndPrint "1.2.1(w)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_x =
            let antecedents = [Imp (P, Dis (Q, R)); Imp (Q, S); Imp (R, S)]
            let succedent = Imp (P, S)
            proveCheckAndPrint "1.2.1(x)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_1_y =
            let antecedents = [Dis (Con (P, Q), Con (P, R))]
            let succedent = Con (P, Dis (Q, R))
            proveCheckAndPrint "1.2.1(y)" pred_fun_arities parameters antecedents succedent
        ()

    let Exercises1_2_2 =
        let Exercise1_2_2_a =
            let antecedents = [Imp (Neg P, Neg Q)]
            let succedent = Imp (Q, P)
            proveCheckAndPrint "1.2.2(a)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_2_b =
            let antecedents = [Dis (Neg P, Neg Q)]
            let succedent = Neg (Con (P, Q))
            proveCheckAndPrint "1.2.2(b)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_c =
            let antecedents = [Neg P; Dis (P, Q)]
            let succedent = Q
            proveCheckAndPrint "1.2.2(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_d =
            let antecedents = [Dis (P, Q); Dis (Neg Q, R)]
            let succedent = Dis (P, R)
            proveCheckAndPrint "1.2.2(d)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_e =
            let antecedents = [Imp (P, Dis (Q, R)); Neg Q; Neg R]
            let succedent = Neg P
            proveCheckAndPrint "1.2.2(e)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_f =
            let antecedents = [Con (Neg P, Neg Q)]
            let succedent = Neg (Dis (P, Q))
            proveCheckAndPrint "1.2.2(f)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_g =
            let antecedents = [Con (P, Neg Q)]
            let succedent = Con (Neg (Imp (R, Q)), Imp (R, Q))
            proveCheckAndPrint "1.2.2(g)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_h =
            let antecedents = [Imp (P, Q); Imp (S, T)]
            let succedent = Imp (Dis (P, S), Con (Q, T))
            proveCheckAndPrint "1.2.2(h)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_2_i =
            let antecedents = [Neg (Dis (Neg P, Q))]
            let succedent = P
            proveCheckAndPrint "1.2.2(i)" pred_fun_arities parameters antecedents succedent
        ()

    let Exercises1_2_3 =
        let Exercise1_2_3_a =
            let antecedents = [Imp (Neg P, P)]
            let succedent = P
            proveCheckAndPrint "1.2.3(a)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_b =
            let antecedents = [Neg P]
            let succedent = Imp (P, Q)
            proveCheckAndPrint "1.2.3(b)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_c =
            let antecedents = [Dis (P, Q); Neg Q]
            let succedent = P
            proveCheckAndPrint "1.2.3(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_d =
            let antecedents = []
            let succedent = Imp (Neg P, Imp (P, Imp (P, Q)))
            proveCheckAndPrint "1.2.3(d)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_e =
            let antecedents = [Neg (Imp (P, Q))]
            let succedent = Imp (Q, P)
            proveCheckAndPrint "1.2.3(e)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_f =
            let antecedents = [Imp (P, Q)]
            let succedent = Dis (Neg P, Q)
            proveCheckAndPrint "1.2.3(f)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_g =
            let antecedents = []
            let succedent = Imp (Dis (Neg P, Q), Imp (P, Q))
            proveCheckAndPrint "1.2.3(g)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_h =
            let antecedents = [Imp (P, Dis (Q, R)); Neg Q; Neg R]
            let succedent = Neg P
            proveCheckAndPrint "1.2.3(h)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_i = 
            let antecedents = [Imp (Con (C, N), T); Con (H, Neg S); Imp (Con (H, Neg (Dis (S, C))), P)]
            let succedent = Imp (Con (N, Neg T), P)
            proveCheckAndPrint "1.2.3(i)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_j =
            let f1 = Con (Neg (Imp (Dis (R, S), Q)), Imp (Dis (R, S), Q))
            let f2 = Con (Imp (P, Q), Neg (Imp (P, Q)))
            proveCheckAndPrint "1.2.3(j1)" pred_fun_arities parameters [f1] f2
            proveCheckAndPrint "1.2.3(j2)" pred_fun_arities parameters [f2] f1
        
        let Exercise1_2_3_k = 
            let antecedents = [Q]
            let succedent = Dis (Con (P, Q), Con (Neg P, Q))
            printfn "We cannot use LEM for the following exercise"
            proveCheckAndPrint "1.2.3(k)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_l =
            let antecedents = [Neg (Con (P, Q))]
            let succedent = Dis (Neg P, Neg Q)
            proveCheckAndPrint "1.2.3(l)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_m =
            let antecedents = [Imp (Con (P, Q), R)]
            let succedent = Dis (Imp (P, R), Imp (Q, R)) 
            proveCheckAndPrint "1.2.3(m)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_n =
            let antecedents = [Con (P, Q)]
            let succedent = Neg (Dis (Neg P, Neg Q))
            proveCheckAndPrint "1.2.3(n)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_o =
            let antecedents = [Neg (Dis (Neg P, Neg Q))]
            let succedent = Con (P, Q)
            proveCheckAndPrint "1.2.3(o)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_p =
            let antecedents = [Imp (P, Q)]
            let succedent = Dis (Neg P, Q)
            proveCheckAndPrint "1.2.3(p)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_q =
            let antecedents = []
            let succedent = Dis (Imp (P, Q), Imp (Q, R))
            proveCheckAndPrint "1.2.3(q)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_r =
            let antecedents = [Imp (P, Q); Imp (Neg P, R); Imp (Neg Q, Neg R)]
            let succedent = Q
            proveCheckAndPrint "1.2.3(r)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_3_s =
            let antecedents = [Imp (P, Q); Imp (R, Neg T); Imp (Q, R)]
            let succedent = Imp (P, Neg T)
            proveCheckAndPrint "1.2.3(s)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_t =
            let antecedents = [Imp (Imp (P, Q), R); Imp (S, Neg P); T; Imp (Con (Neg S, T), Q)]
            let succedent = R
            proveCheckAndPrint "1.2.3(t)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_u =
            let antecedents = [Dis (Imp (S, P), Imp (T, Q))]
            let succedent = Dis (Imp (S, Q), Imp (T, P))
            proveCheckAndPrint "1.2.3(u)" pred_fun_arities parameters antecedents succedent

        let Exercise1_2_3_v =
            let antecedents = [Imp (Con (P, Q), R); Imp (R, S); Con (Q, Neg S)]
            let succedent = Neg P
            proveCheckAndPrint "1.2.3(v)" pred_fun_arities parameters antecedents succedent
        ()
    
    let Exercises_1_2_5 =
        let Exercise1_2_5_a =
            let antecedents = []
            let succedent = Imp (Imp (Imp (P, Q), Q), Imp (Imp (Q, P), P))
            proveCheckAndPrint "1.2.5(a)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_5_b =
            let antecedents = []
            let succedent = Imp (Imp (Imp (Q, P), P), Imp (Imp (P, Q), Q))
            proveCheckAndPrint "1.2.5(b)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_5_c =
            let antecedents = []
            let succedent = Imp (Con (Imp (P, Q), Imp (Q, P)), Imp (Dis (P, Q), Con (P, Q)))
            proveCheckAndPrint "1.2.5(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_2_5_d =
            let antecedents = []
            let succedent = Imp (Imp (P, Q), Imp (Imp (Neg P, Q), Q))
            proveCheckAndPrint "1.2.5(d)" pred_fun_arities parameters antecedents succedent
        ()
 
    let Exercise1_4_1 =
        let counter_model_opt = equivalentFormulas (Dis (Neg P, Q)) (Imp (P, Q))
        match counter_model_opt with
        | Some counter ->
            failwith "Exercise1_4_1 has failed."
        | None -> 
            printfn "Exercise 1.4.1:"
            printfn "%s" (ppTruthTable (Dis (Neg P, Q)))
            printfn "%s" (ppTruthTable (Imp (P, Q)))
    
    let Exercises1_4_2 =
        let Exercise1_4_2_a =
            printfn "Exercise 1.4.2(a):"
            printfn "%s" (ppTruthTable (Imp (Imp (Imp (P, Q), P), P)) )
        
        let Exercise1_4_2_b =
            printfn "Exercise 1.4.2(b):"
            printfn "%s" (ppTruthTable (Imp (Con (Neg P, Q), Con (P, Dis (Q, Neg R)))))
        
        let Exercise1_4_2_c =
            printfn "Exercise 1.4.2(c):"
            printfn "%s" (ppTruthTable (Dis (P, Neg (Con (Q, Imp (R, Q))))))
        
        let Exercise1_4_2_d =
            printfn "Exercise 1.4.2(d):"
            printfn "%s" (ppTruthTable (Imp (Con (P, Q), Dis (P, Q))))
        
        let Exercise1_4_2_e =
            printfn "Exercise 1.4.2(e):"
            printfn "%s" (ppTruthTable (Imp (Imp (Imp (P, Neg Q), Neg P), Q)))
        
        let Exercise1_4_2_f =
            printfn "Exercise 1.4.2(f):"
            printfn "%s" (ppTruthTable (Dis (Imp (P, Q), Imp (P, Neg Q))))
        
        let Exercise1_4_2_g =
            printfn "Exercise 1.4.2(g):"
            printfn "%s" (ppTruthTable (Imp (Imp (Imp (P, Q), P), P)))
        
        let Exercise1_4_2_h =
            printfn "Exercise 1.4.2(h):"
            printfn "%s" (ppTruthTable (Imp (Imp (Dis (P, Q), R), Dis (Imp (P, R), Imp (Q, R)))))
        
        let Exercise1_4_2_i =
            printfn "Exercise 1.4.2(i):"
            printfn "%s" (ppTruthTable (Imp (Imp (P, Q), Imp (Neg P, Neg Q))))
        ()

    let Exercises1_4_3 =
        let Exercise1_4_3_a =
            printfn "Exercise 1.4.3(a):"
            printValuation (Map.ofList ["Q", true; "R", true; "P", false]) (Neg (Con (Imp (Q, Neg P), Imp (P, Dis (R, Q)))))
        
        let Exercise1_4_3_b =
            printfn "Exercise 1.4.3(b):"
            printValuation (Map.ofList ["Q", true; "R", false; "P", false]) (Con (Neg (Dis (P, Imp (Q, Neg P))), R))
        
        let Exercise1_4_3_c =
            printfn "Exercise 1.4.3(c):"
            printValuation (Map.ofList ["Q", false; "R", true; "P", true]) (Neg (Imp (Neg (Imp (Dis (R, P), Q)), Con (Q, P))))
        
        let Exercise1_4_3_d =
            printfn "Exercise 1.4.3(d):"
            printValuation (Map.ofList ["Q", true; "R", false; "P", false]) (Neg (Imp (Neg (Imp (Dis (R, P), Q)), Con (Q, P))))
        ()

    let Exercises1_4_4 =
        let Exercise1_4_4_a =
            printfn "Exercise 1.4.4(a):"
            printValuation (Map.ofList ["Q", true; "P", false]) (Imp (P, Dis (Neg Q, Imp (Q, P))))
        
        let Exercise1_4_4_b =
            printfn "Exercise 1.4.4(b):"
            printValuation (Map.ofList ["Q", true; "R", true; "P", false]) (Neg (Con (Con (Neg Q, Imp (P, R)), Imp (R, Q))))
        ()

    let Exercise1_4_5 =
        let f = Neg (Con (Imp (Q, Neg P), Imp (P, Dis (R, Q))))
        printfn "Exercise 1.4.5:"
        match validFormulaUsingTruthTable (Neg f) with
        | Some valuation ->
            if validFormulaUsingTruthTable f |> Option.isNone then
                printfn "Formula %s is valid and is therefore also satisfiable." (ppFormula f)
            else 
                printfn "Formula %s is not valid but it is satisfiable." (ppFormula f)
                printValuation valuation f
        | None ->
            printfn "Formula %s is invalid and is therefore not satisfiable." (ppFormula f)
        printfn "%s" (ppTruthTable f)

    let Exercises1_4_12 =
        let Exercise1_4_12_a =
            let antecedents = [Dis (Neg P, Imp (Q, P))]
            let succedent = Con (Neg P, Q)
            proveCheckAndPrint "1.4.12(a)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_12_b =
            let antecedents = [Imp (Neg R, Dis (P, Q)); Dis (R, Neg Q)]
            let succedent = Imp (R, Q)
            proveCheckAndPrint "1.4.12(b)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_12_c =
            let antecedents = [Imp (P, Imp (Q, R))]
            let succedent = Imp (P, Imp (R, Q))
            proveCheckAndPrint "1.4.12(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_12_d =
            let antecedents = [Imp (Neg P, Dis (P, Q))]
            let succedent = Neg Q
            proveCheckAndPrint "1.4.12(d)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_12_e =
            let antecedents = [Imp (P, Dis (Neg Q, R)); Neg R]
            let succedent = Imp (Neg Q, Neg P)
            proveCheckAndPrint "1.4.12(e)" pred_fun_arities parameters antecedents succedent
        ()
    
    let Exercises1_4_13 =
        let Exercise1_4_13_a =
            let antecedents = [Dis (P, Q)]
            let succedent = Con (P, Q)
            proveCheckAndPrint "1.4.13(a)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_13_b =
            let antecedents = [Imp (Neg P, Neg Q)]
            let succedent = Imp (Neg Q, Neg P)
            proveCheckAndPrint "1.4.13(b)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_13_c =
            let antecedents = [Imp (P, Q)]
            let succedent = Dis (P, Q)
            proveCheckAndPrint "1.4.13(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise1_4_13_d =
            let antecedents = [Imp (P, Dis (Q, R))]
            let succedent = Con (Imp (P, Q), Imp (P, R))
            proveCheckAndPrint "1.4.13(d)" pred_fun_arities parameters antecedents succedent
        ()

    let Exercises1_4_16 =
        let Exercise1_4_16_a =
            let antecedents = [Con (P, Neg Q)]
            let succedent = Neg (Imp (P, Q))
            proveCheckAndPrint "1.4.16(a)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_b =
            let antecedents = [Con (Neg P, Neg Q)]
            let succedent = Imp (P, Q)
            proveCheckAndPrint "1.4.16(b)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_c =
            let antecedents = [Dis (Neg P, Q)]
            let succedent = Imp (P, Q)
            proveCheckAndPrint "1.4.16(c)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_d =
            let antecedents = [Con (P, Q)]
            let succedent = Imp (P, Q)
            proveCheckAndPrint "1.4.16(d)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_e =
            let antecedents = [Con (Neg P, Q)]
            let succedent = Neg (Con (P, Q))
            proveCheckAndPrint "1.4.16(e)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_f =
            let antecedents = [Con (Neg P, Neg Q)]
            let succedent = Neg (Con (P, Q))
            proveCheckAndPrint "1.4.16(f)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_g =
            let antecedents = [Con (P, Neg Q)]
            let succedent = Neg (Con (P, Q))
            proveCheckAndPrint "1.4.16(g)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_h =
            let antecedents = [Con (Neg P, Neg Q)]
            let succedent = Neg (Dis (P, Q))
            proveCheckAndPrint "1.4.16(h)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_i =
            let antecedents = [Con (P, Q)]
            let succedent = Dis (P, Q)
            proveCheckAndPrint "1.4.16(i)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_j =
            let antecedents = [Con (Neg P, Q)]
            let succedent = Dis (P, Q)
            proveCheckAndPrint "1.4.16(j)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_16_k =
            let antecedents = [Con (P, Neg Q)]
            let succedent = Dis (P, Q)
            proveCheckAndPrint "1.4.16(k)" pred_fun_arities parameters antecedents succedent
        ()

    let Exercises1_4_17 =
        let Exercise1_4_17_a =
            let antecedents = []
            let succedent = Dis (Imp (P, Q), Imp (Q, R))
            proveCheckAndPrint "1.4.17(a)" pred_fun_arities parameters antecedents succedent

        let Exercise1_4_17_b =
            let antecedents = []
            let succedent = Imp (Dis (Imp (Q, Dis (P, Imp (Q, P))), Neg (Imp (P, Q))), P)
            proveCheckAndPrint "1.4.17(b)" pred_fun_arities parameters antecedents succedent
        ()

    let Exercises1_5_2 =
        let f_1_5_2 = Imp (P, Dis (Q, R))
        let Exercise1_5_2_a =
            let f_1_5_2_a = Dis (Q, Dis (Neg P, R))
            let antecedents = []
            let succedent = Con (Imp (f_1_5_2, f_1_5_2_a), Imp (f_1_5_2_a, f_1_5_2))
            proveCheckAndPrint "1.5.2(a)" pred_fun_arities parameters antecedents succedent

        let Exercise1_5_2_b =
            let f_1_5_2_b = Imp (Con (Q, Neg R), P)
            let antecedents = []
            let succedent = Con (Imp (f_1_5_2, f_1_5_2_b), Imp (f_1_5_2_b, f_1_5_2))
            proveCheckAndPrint "1.5.2(b)" pred_fun_arities parameters antecedents succedent

        let Exercise1_5_2_c =
            let f_1_5_2_c = Imp (Con (P, Neg R), Q)
            let antecedents = []
            let succedent = Con (Imp (f_1_5_2, f_1_5_2_c), Imp (f_1_5_2_c, f_1_5_2))
            proveCheckAndPrint "1.5.2(c)" pred_fun_arities parameters antecedents succedent

        let Exercise1_5_2_d =
            let f_1_5_2_d = Imp (Con (Neg Q, Neg R), Neg P)
            let antecedents = []
            let succedent = Con (Imp (f_1_5_2, f_1_5_2_d), Imp (f_1_5_2_d, f_1_5_2))
            proveCheckAndPrint "1.5.2(d)" pred_fun_arities parameters antecedents succedent
        ()

    let Exercise1_5_9 =
        let f = Neg (Imp (P, Neg (Con (Q, Imp (Neg P, Q)))))
        let f_cnf, _, _ = toCNF f
        printfn "Exercise 1.5.9:"
        printfn "CNF (NNF (IMPL_FREE %s)) = %s\n" (ppFormula f) (ppFormula f_cnf)

    let Exercises2_3_9 =
        let Exercise2_3_9_ab =
            let f = Imp (Pred ("S", []), Exi (("x", Unit), Pred ("Q", [Var "x"])))
            let f_pnf, toPNFProof, fromPNFProof = toPNF f
            let pred_fun_arities =  Map.ofList [("S", (None, [])); ("Q", (None, [Unit]))]
            let proof = fromPNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f_pnf],f, proof) |> normalizeProof
            printfn "Exercise 2.3.9(a):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f_pnf]) f)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema

            let proof = toPNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof 
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f],f_pnf, proof) |> normalizeProof
            printfn "Exercise 2.3.9(b):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_9_c =
            let f = Imp (Exi (("x", Unit), Pred ("P", [Var "x"])), Pred ("S", []))
            let f_pnf, toPNFProof, fromPNFProof = toPNF f
            let pred_fun_arities =  Map.ofList [("S", (None, [])); ("P", (None, [Unit]))]
            let proof = toPNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pnf, proof) |> normalizeProof
            printfn "Exercise 2.3.9(c):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_9_d =
            let f = Imp (All (("x", Unit), Pred ("P", [Var "x"])), Pred ("S", []))
            let f_pnf, toPNFProof, fromPNFProof = toPNF f
            let pred_fun_arities =  Map.ofList [("S", (None, [])); ("P", (None, [Unit]))]
            let proof = toPNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pnf, proof) |> normalizeProof
            printfn "Exercise 2.3.9(d):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_9_g =
            let f = All (("x", Unit), Imp (Pred ("P", [Var "x"]), Pred ("Q", [Var "x"])))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = fromPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f_pcnf], f, proof) |> normalizeProof
            printfn "Exercise 2.3.9(g):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f_pcnf]) f)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_9_j =
            let f = Exi (("x", Unit), Neg (Con (Pred ("P", [Var "x"]), Neg (Pred ("Q", [Var "x"])))))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = fromPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f_pcnf], f, proof) |> normalizeProof
            printfn "Exercise 2.3.9(j):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f_pcnf]) f)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_9_p =
            let f = Neg (All (("x", Unit), Neg (Pred ("P", [Var "x"]))))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = toPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pcnf, proof) |> normalizeProof
            printfn "Exercise 2.3.9(p):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pcnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_9_q =
            let f = Neg (Exi (("x", Unit), Pred ("P", [Var "x"])))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = fromPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f_pcnf], f, proof) |> normalizeProof
            printfn "Exercise 2.3.9(q):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f_pcnf]) f)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema

        let Exercise2_3_9_r =
            let f = Neg (Exi (("x", Unit), Pred ("P", [Var "x"])))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = toPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pcnf, proof) |> normalizeProof
            printfn "Exercise 2.3.9(r):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pcnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        ()
    
    let Exercises2_3_10 =
        let Exercise2_3_10_a =
            let antecedents = [Dis (P, Q)]
            let succedent = Neg (Con (Neg P, Neg Q))
            proveCheckAndPrint "2.3.10(a)" pred_fun_arities parameters antecedents succedent

        let Exercise2_3_10_b =
            let f = Neg (All (("x", Unit), Neg (Pred ("P", [Var "x"]))))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = toPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pcnf, proof) |> normalizeProof
            printfn "Exercise 2.3.10(b):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pcnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        
        let Exercise2_3_10_c =
            let antecedents = [Neg (Con (Neg P, Neg Q))]
            let succedent = Dis (P, Q)
            proveCheckAndPrint "2.3.10(c)" pred_fun_arities parameters antecedents succedent
        
        let Exercise2_3_10_d =
            let f = All (("x", Unit), Neg (Con (Neg (Pred ("P", [Var "x"])), Neg (Pred ("Q", [Var "x"])))))
            let f_pcnf, toPCNFProof, fromPCNFProof = toPCNF f
            let pred_fun_arities =  Map.ofList [("Q", (None, [Unit])); ("P", (None, [Unit]))]
            let proof = toPCNFProof (Assumption "premise")
            let parameters = extractParametersProof Set.empty proof
            let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pcnf, proof) |> normalizeProof
            printfn "Exercise 2.3.10(d):"
            printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pcnf)
            printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
            check true proof_schema
        ()
    
    let Exercise2_3_12 =
        let f = Imp (S, All (("x", Unit), Pred ("Q", [Var "x"])))
        let f_pnf, toPNFProof, fromPNFProof = toPNF f
        let pred_fun_arities =  Map.ofList [("S", (None, [])); ("Q", (None, [Unit]))]
        let proof = toPNFProof (Assumption "premise")
        let parameters = extractParametersProof Set.empty proof
        let proof_schema = (pred_fun_arities, parameters, Map.ofList ["premise", f], f_pnf, proof) |> normalizeProof
        printfn "Exercise 2.3.12:"
        printfn "%s" (ppSequent (Map.ofList ["premise", f]) f_pnf)
        printfn "%s" (makeBoxProof proof_schema |> ppBoxProof)
        check true proof_schema
    
    ()
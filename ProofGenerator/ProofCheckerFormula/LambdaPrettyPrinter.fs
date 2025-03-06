module LambdaPrettyPrinter

open ProofSyntax
open Substitute

(*
Okay so what is my idea? I am going to make a type annotated thing?

Then all overall Lambda "terms" are gonna have a type of Formula
And then the variable in the lambda can be different?

*)

type LambdaType =
    | F of Formula
    | T

type LambdaTerm =
  | V of string
  | Lambda of (string * LambdaType) * LambdaTerm // Depending on the LambdaType of the variable it can be either implication or forall quantifier 
  | App of LambdaTerm * LambdaTerm
  | ConL of LambdaTerm  * LambdaTerm
  | ExiTpl of (Term * string * LambdaTerm)
  | Fst of LambdaTerm
  | Snd of LambdaTerm
  | Inl of LambdaTerm
  | Inr of LambdaTerm
  | Case of LambdaTerm * (string * LambdaTerm) * (string * LambdaTerm)
  | Let of ((string * string) * LambdaTerm) * LambdaTerm // For ExiE let (x, u) = (t, M) in N
  | LTop
  | Abort // This might be a bit misunderstood?

let rec negToImpBotFormula f =
  let nibf = negToImpBotFormula
  match f with
  | Neg f' -> Imp (nibf f', Bot)
  | Pred _ | Eq _ | Top | Bot -> f
  | Con (f1, f2) -> Con (nibf f1, nibf f2)
  | Dis (f1, f2) -> Dis (nibf f1, nibf f2)
  | Imp (f1, f2) -> Imp (nibf f1, nibf f2)
  | All (v, f) -> All (v, nibf f)
  | Exi (v, f) -> Exi (v, nibf f)

and negToImpBotProof proof =
  let nibf = negToImpBotFormula
  let nibp = negToImpBotProof
  match proof with
  | TopI
  | EqI _
  | Assumption _ -> proof
  | ConE1 p -> ConE1 (nibp p)
  | ConE2 p -> ConE2 (nibp p)
  | AllE (p, t) -> AllE (nibp p, t)
  | ConI  (p1, p2) -> ConI (nibp p1, nibp p2)
  | ImpE  (p1, p2) -> ImpE (nibp p1, nibp p2)
  | NegE  (p1, p2) -> NegE (nibp p1, nibp p2)
  | DisI1 (p1, f2) -> DisI1 (nibp p1, nibf f2)
  | DisI2 (f1, p2) -> DisI2 (nibf f1, nibp p2)
  | BotE  (p, f) -> BotE (nibp p, nibf f)
  | Cut (p1, (a, f, p2)) -> Cut (nibp p1, (a, nibf f, nibp p2))
  | ImpI  ((a, f), p) -> ImpI ((a, nibf f), nibp p)
  | NegI  ((a, f), p) -> NegI ((a, nibf f), nibp p)
  | PBC   ((a, f), p) -> PBC ((a, nibf f), nibp p)
  | DisE (p, (a1, p1), (a2, p2)) -> DisE (nibp p, (a1, nibp p1), (a2, nibp p2))
  | ExiE (a, p1, (v, p2)) -> ExiE (a, nibp p1, (v, nibp p2))
  | ExiI (f, p, t, v) -> ExiI (nibf f, nibp p, t, v)
  | AllI ((v1, p), v2) -> AllI ((v1, nibp p), v2)
  | EqE ((f, v), p1, p2) -> EqE ((nibf f, v), nibp p1, nibp p2)

and negToImpBotPreprocessor antecedents proof =
    (Map.map (fun _ f -> negToImpBotFormula f) antecedents, negToImpBotProof proof)

let rec translateProofToLambda (antecedents : Map<string, Formula>) (proof : Proof) : (LambdaTerm * Formula) =
  let tptl = translateProofToLambda antecedents
  match proof with
  | Assumption x ->
    match Map.tryFind x antecedents with
    // | Some (Neg f) -> (Lambda (("x", F f), LBot), Imp (f, Bot)) // Preprocessor should have done this.
    | Some f -> (V x, f)
    | None -> failwithf "Assumption %s was not active." x
  | ConE1 p ->
    let (lp, tp) = tptl p in
        match tp with
        | Con (f1, f2) ->
            (Fst lp, f1)
        | _ -> failwithf "Expected type of lambdaterm to be Con for ConE1 but was %s" (ppFormula tp) 
  | ConE2 p ->
      let (lp, tp) = tptl p in
        match tp with
        | Con (f1, f2) -> (Snd lp, f2)
        | _ -> failwithf "Expected type of lambdaterm to be Con for ConE2 but was %s" (ppFormula tp) 
  | ConI (p1, p2) ->
    let ((lp1, tp1), (lp2, tp2)) = (tptl p1, tptl p2) in
        (ConL (lp1, lp2), Con (tp1, tp2))
  | DisE (p, (a1, p1), (a2, p2)) ->
    let (lp, tp) = tptl p in
      match tp with
      | Dis (f1, f2) ->
        let (lp1, tp1) = translateProofToLambda (Map.add a1 f1 antecedents) p1
        let (lp2, tp2) = translateProofToLambda (Map.add a2 f2 antecedents) p2
        if tp1 = tp2 then
            (Case (lp, (a1, lp1), (a2, lp2)), tp1)
        else failwithf "Expected the type of the two proofs in DisE to match but was %s <> %s" (ppFormula tp1) (ppFormula tp2)
      | _ -> failwithf "Expected type of lambdaterm to be Dis for DisE but was %s" (ppFormula tp)
  | DisI1 (p, f2) ->
    let (lp, tp) = tptl p in
    (Inl (lp), Dis (tp, f2))
  | DisI2 (f1, p) ->
    let (lp, tp) = tptl p in
    (Inr (lp), Dis (f1, tp))
  | ImpE (p1, p2) ->
    let (lp_imp, tp_imp) = tptl p1
    let (lp_lhs, tp_lhs) = tptl p2
    match tp_imp with
    | Imp (lhs, rhs) when lhs = tp_lhs ->
        match lp_imp with
        | Lambda ((_, F imp_tp_lhs), _) when imp_tp_lhs = tp_lhs -> (App (lp_imp, lp_lhs), rhs)
        | _ -> failwithf "Expected lambdaterm to be Lambda with Formula variable but was %A" (lp_imp)
    | _ -> failwithf "Expected p1 to be imp %s and p2 to be LHS of imp %s" (ppFormula tp_imp) (ppFormula tp_lhs)
  | ImpI ((x, lhs_tp), p) ->
    let (lp, rhs_tp) = translateProofToLambda (Map.add x lhs_tp antecedents) p
    (Lambda ((x, F lhs_tp), lp), Imp (lhs_tp, rhs_tp))
  | NegE (p1, p2) ->
    printfn "NegE p1: %A p2 : %A" p1 p2
    let (lp, tp) = tptl p1
    let (lp_neg, tp_neg) = tptl p2
    match (tp, tp_neg) with
    | (f, Imp (f', Bot)) when f = f' -> // if it should somehow have been transformed to a imp already?
        (App (Lambda (("x", F f'), Abort), lp), Bot)
    | _ -> failwithf "For NegE we expect the one formula to be a negation of the other: %s and %s" (ppFormula tp) (ppFormula tp_neg)
  | NegI ((x, f), p) ->
    let (lp, rhs_tp) = translateProofToLambda (Map.add x f antecedents) p
    match rhs_tp with
    | Bot -> (Lambda ((x, F f), lp), Imp (f, Bot))
    | _ -> failwithf "Expected RHS of NegI to be Bot but was %s" (ppFormula rhs_tp)
  | BotE (p, f) ->
    match tptl p with
    | (Abort, Bot) -> (Abort, f)
    | (lp, tp) -> failwithf "Expected BotE to get proof of Bot but got %s" (ppFormula tp)
  | TopI -> (LTop, Top)
  | PBC ((x, f), p) ->
    // (AssumpName * Formula) * Proof
    let (lp, tp) = translateProofToLambda (Map.add x (Imp (f, Bot)) antecedents) p
    match tp with
    | Bot -> (Lambda ((x, F (Imp (f, Bot))), lp), f)
    | _ -> failwithf "Expected PBC to get proof of Bot but got %s" (ppFormula tp)
    
  | _ -> failwith "Rest not implemented yet"

//   | ExiE (a, p1, (x, p2)) ->
//   | ExiI (_, p, t, x) ->
//   | AllE (p, t) ->
//     let (lp, tp) = tptl p
//     match (lp, tp) with
//     | (Lambda ((x, T), all_lp), All (x', all_f))  ->
//       (all_lp[t/x], substitute t x' all_f)
//     | _ -> failwithf "LambdaTerm %A and universal formula %s" lp (ppFormula tp)
//   | AllI ((x', p), x) -> // (VarName * Proof) * VarName
//     let (lp, tp) = tptl p
//     (all_lp[x/x], substitute t x' all_f)
    
    
//   | _ -> failwith "Equal not implemented yet"
//   | EqI t -> Abs ("x", Var "refl")
//   | EqE ((_, x), p1, p2) -> 
//       App (App (Var "eq_elim", translateProof p1), Abs (x, translateProof p2))


// let rec ppLambdaTerm lt =
//     let pplt = ppLambdaTerm
//     match lt with
//     | Var v -> v
//     | Abs (x, M) -> sprintf "λ%s.(%s)" x (pplt M)       // λx. M 
//     | App (lt1, lt2) -> sprintf "(%s %s)" (pplt lt1) (pplt lt2)   // M N
//     | Pair (lt1, lt2) -> sprintf "(%s, %s)" (pplt lt1) (pplt lt2) // (M, N)
//     | Fst lt -> sprintf "(fst %s)" (pplt lt)                // π₁ M
//     | Snd lt -> sprintf "(snd %s)" (pplt lt)                // π₂ M
//     | Inl lt -> sprintf "(inll %s)" (pplt lt)               // Left injection
//     | Inr lt -> sprintf "(inlr %s)" (pplt lt)                // Right injection
//     | Case (M, (nl, ltl), (nr, ltr)) -> sprintf "case(%s, %s.%s, %s.%s)" (pplt M) nl (pplt ltl) nr (pplt ltr)  // Case analysis
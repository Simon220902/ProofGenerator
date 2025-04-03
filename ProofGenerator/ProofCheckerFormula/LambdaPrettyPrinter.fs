module LambdaPrettyPrinter

open ProofSyntax
open ProofChecker
open Substitute
(*
  Goals:
  - Ensuring "minimal syntax" is sufficient we want to be able to do Bi-directional type-checking.
  - Be more aware of what is needed in a proof syntax.
  - Be able to print out proofs in lambda syntax.
*)

type LambdaIntro =
  | Tuple of LambdaIntro * LambdaIntro
  | ExiTuple of Term * LambdaIntro //[Term, LambdaIntro] 
  | ExiElim of VarName * AssumpName * LambdaElim * LambdaIntro // let [VarName, AssumpName] = LambdaElim in LambdaIntro
  | LambdaImp of AssumpName * LambdaIntro
  | LambdaNeg of AssumpName * LambdaIntro
  | LambdaPBC of AssumpName * LambdaIntro // It will be difficult to actually see what this proves but let's try it here.
  | LambdaAll of VarName * LambdaIntro
  | Inl of LambdaIntro
  | Inr of LambdaIntro
  | Case of LambdaElim * (AssumpName * LambdaIntro) * (AssumpName * LambdaIntro)
  | Unit
  | Abort of LambdaElim
  | ElimTerm of LambdaElim
  | Refl

and LambdaElim =
  | Hyp of AssumpName
  | AppImp of LambdaElim * LambdaIntro
  | AppNeg of LambdaElim * LambdaIntro
  | AppAll of LambdaElim * Term
  | Fst of LambdaElim
  | Snd of LambdaElim
  // | Coercion of LambdaIntro * Formula
  // We will use the Cut rule instead of coercion.
  // let AssumpName : Formula = LambdaIntro in LambdaElim
  | Let of AssumpName * Formula * LambdaIntro * LambdaElim // We are unsure whether the last proof should be an intro or elim
  // This comes from ATP p. 129
  | Subst of (VarName * Formula) * LambdaElim * LambdaIntro // Subst ((x, A), LambdaElim{is a proof of s=t}, LambdaIntro{is a proof of [s/x]A} ==> [t/x]A

let rec proofToIntro pred_fun_arities active_variables (antecedents : Map<AssumpName, Formula>) proof : LambdaIntro =
  let ptI = proofToIntro pred_fun_arities active_variables antecedents
  let ptE = proofToElim pred_fun_arities active_variables antecedents
  match proof with
  | Assumption _ | ImpE  _ | NegE _ | ConE1 _ | ConE2 _ | Cut _ | AllE _ | EqE _ -> ElimTerm (ptE proof)
  | ConI  (p1, p2) -> Tuple (ptI p1, ptI p2)
  | DisE  (dis_p, (a1, p1), (a2, p2)) ->
    let (f1, f2) = match cp_consistency true pred_fun_arities active_variables antecedents dis_p with Dis (f1, f2) -> (f1, f2) | _ ->  failwith "LambdaIntro failed for DisE"
    let t1 = proofToIntro pred_fun_arities active_variables (Map.add a1 f1 antecedents) p1
    let t2 = proofToIntro pred_fun_arities active_variables (Map.add a2 f2 antecedents) p2
    Case (ptE dis_p, (a1, t1), (a2, t2))
  | DisI1 (p, _) -> Inl (ptI p)
  | DisI2 (_, p) -> Inr (ptI p)
  | ImpI  ((a, f), p) ->
    let t = proofToIntro pred_fun_arities active_variables (Map.add a f antecedents) p
    LambdaImp (a, t)
  | NegI  ((a, f), p) ->
    let t = proofToIntro pred_fun_arities active_variables (Map.add a f antecedents) p
    LambdaNeg (a, t)
  | PBC   ((a, f), p) ->
    let t = proofToIntro pred_fun_arities active_variables (Map.add a f antecedents) p
    LambdaPBC (a, t)
  | BotE  (p, f) -> Abort (ptE p)
  | TopI -> Unit
  | ExiE (u, pe, (x, pi)) ->
    let te = ptE pe
    let ti =
      let fe = cp_consistency true pred_fun_arities active_variables antecedents pe
      match fe with
      | Exi (x', f) -> // THIS WAS COPIED AND ALTERED FROM CHECK!
        if Set.contains x active_variables then failwith "ExiE fail 1"
        let antecedents' = Map.add u (substitute (Var x) x' f) antecedents
        let active_variables' = Set.add x active_variables
        proofToIntro pred_fun_arities active_variables' antecedents' pi
      | not_exi_f -> failwith "ExiE fail 2"
    ExiElim (x, u, te, ti)
  | ExiI (f, p, t, v) ->  ExiTuple (t, ptI p)
  | AllI ((v1, p), v2) -> LambdaAll (v1, ptI p)
  | EqI _ -> Refl

and proofToElim pred_fun_arities active_variables (antecedents : Map<AssumpName, Formula>) proof : LambdaElim =
  let ptI = proofToIntro pred_fun_arities active_variables antecedents
  let ptE = proofToElim pred_fun_arities active_variables antecedents
  match proof with
  | Assumption assump_name -> Hyp assump_name
  | ImpE (p1, p2) -> AppImp (ptE p1, ptI p2)
  | NegE (p1, p2) -> AppNeg (ptE p1, ptI p2)
  | ConE1 p -> Fst (ptE p)
  | ConE2 p -> Snd (ptE p)
  | AllE (p, t) -> AppAll (ptE p, t)
  | Cut   (pf, (af, f, pb)) ->
    let tb = proofToElim pred_fun_arities active_variables (Map.add af f antecedents) pb
    Let (af, f, ptI pf, tb)
  | ConI  _  | DisE  _| DisI1 _ | DisI2 _ | ImpI  _ | NegI _ | BotE _ | TopI | PBC _ | ExiE _ | ExiI _ | AllI _ | EqI _ ->
    let free_assump_name = pickFreeAssumptionName [proof] "coercion_hyp"
    let f = cp_consistency true pred_fun_arities active_variables antecedents proof
    let t = ptI proof
    Let (free_assump_name, f, t, Hyp free_assump_name)
  | EqE ((f, x), p_s_eq_t, p_f_s) ->
    Subst ((x, f), ptE p_s_eq_t, ptI p_f_s)

let rec ppLambdaIntro (lI : LambdaIntro) : string =
  let pplI = ppLambdaIntro
  let pplE = ppLambdaElim
  match lI with
  | Tuple (li1, li2) -> sprintf "(%s, %s)" (pplI li1) (pplI li2)
  | ExiTuple (t, li) -> sprintf "[%s, %s]" (ppTerm t) (pplI li)
  | ExiElim (x, u, le, li) -> sprintf "let [%s, %s] = %s in %s" x u (pplE le) (pplI li)
  | LambdaImp (x, li) -> sprintf "(\\%s.%s)" x (pplI li)
  | LambdaNeg (x, li) -> sprintf "(mu %s.%s)" x (pplI li)
  | LambdaPBC (x, li) -> sprintf "(PBC %s.%s)" x (pplI li)
  | LambdaAll (x, li) -> sprintf "(?%s.%s)" x (pplI li)
  | Inl li -> sprintf "inl(%s)" (pplI li)
  | Inr li -> sprintf "inr(%s)" (pplI li)
  | Case (le, (a1, li1), (a2, li2)) -> sprintf "case(%s, %s.%s, %s.%s)" (pplE le) a1 (pplI li1) a2 (pplI li2) 
  | Unit -> "()"
  | Abort le -> sprintf "abort(%s)" (pplE le)
  | ElimTerm le -> pplE le
  | Refl -> "refl"

and ppLambdaElim (lE : LambdaElim) : string =
  let pplI = ppLambdaIntro
  let pplE = ppLambdaElim
  match lE with
  | Hyp h -> h
  | AppImp (le, li) -> sprintf "(%s %s)" (pplE le) (pplI li)
  | AppNeg (le, li) -> sprintf "(%s * %s)" (pplE le) (pplI li)
  | AppAll (le, t) -> sprintf "(%s ! %s)" (pplE le) (ppTerm t)
  | Fst le -> sprintf "(fst %s)" (pplE le)
  | Snd le -> sprintf "(snd %s)" (pplE le)
  | Let (x, f, li, le) -> sprintf "let %s : %s = %s in %s" x (ppFormula f) (pplI li) (pplE le)
  | Subst ((x, f), le, li) ->
    sprintf "subst{%s.%s}(%s, %s)" x (ppFormula f) (pplE le) (pplI li)
module Substitute

open ProofSyntax
open OccursFreeIn

// Returns [term/var]f
let rec termSub (term : Term) (var : VarName) term' =
    let termSub = termSub term var
    match term' with
    | Var var_name when var_name = var -> term
    | Var var_name -> term'
    | Fun (name, terms) -> Fun (name, List.map termSub terms)
let rec substitute (term : Term) (var : VarName) (f : Formula) : Formula =
  let rec pickFreeName (v : VarName) (term : Term) (formula : Formula) : VarName =
    if occursFreeInTerm v term || occursFreeIn v formula then pickFreeName (v+"'") term formula
    else v
  let sub = substitute term var
  match f with
  | Top -> Top
  | Bot -> Bot
  | Neg f' -> Neg (sub f')
  | Con (f1, f2) -> Con (sub f1, sub f2)
  | Dis (f1, f2) -> Dis (sub f1, sub f2)
  | Imp (f1, f2) -> Imp (sub f1, sub f2)
  | Pred (pred_name, terms) -> Pred (pred_name, List.map (termSub term var) terms)
  | All ((var_name, _), f') when var_name = var -> f    
  | Exi ((var_name, _), f') when var_name = var -> f
  | All ((var_name, sort), f') when occursFreeInTerm var_name term ->
    let var_name' = pickFreeName var_name term f'
    let f'' = substitute (Var var_name') var_name f' // f'' = f'[var_name' / var_name]
    All ((var_name', sort), substitute term var f'') // All var_name'. (f''[term / var_name])
  | Exi ((var_name, sort), f') when occursFreeInTerm var_name term ->
    let var_name' = pickFreeName var_name term f'
    let f'' = substitute (Var var_name') var_name f'
    Exi ((var_name', sort), substitute term var f'')
  | All (var_name, f') -> All (var_name, sub f')
  | Exi (var_name, f') -> Exi (var_name, sub f') 
  | Eq  (t1, t2) -> Eq (termSub term var t1, termSub term var t2)

let rec proofSubstituteVariable (prev_var : VarName) (term : Term) (proof : Proof) : Proof =
  let sub = proofSubstituteVariable prev_var term
  match proof with
  | Assumption _ | TopI -> proof
  | DisE (p1, (a1, p2), (a2, p3)) -> DisE (sub p1, (a1, sub p2), (a2, sub p3))
  | ConE1 p1 -> ConE1 (sub p1)
  | ConE2 p1 -> ConE2 (sub p1)
  | ConI (p1, p2) -> ConI (sub p1, sub p2)
  | ImpE (p1, p2) -> ImpE (sub p1, sub p2)
  | NegE (p1, p2) -> NegE (sub p1, sub p2)
  | Cut (p1, (a1, f1, p2)) ->
    let f1' = substitute (term) prev_var f1
    Cut (sub p1, (a1, f1', sub p2))
  | ImpI ((a1, f1), p1) ->
    let f1' = substitute (term) prev_var f1
    ImpI ((a1, f1'), sub p1)
  | NegI ((a1, f1), p1) ->
    let f1' = substitute (term) prev_var f1
    NegI ((a1, f1'), sub p1)
  | PBC ((a1, f1), p1) ->
    let f1' = substitute term prev_var f1
    PBC ((a1, f1'), sub p1)
  | DisI1 (p1, f1) ->
    let f1' = substitute term prev_var f1
    DisI1 (sub p1, f1')
  | DisI2 (f1, p1) ->
    let f1' = substitute term prev_var f1
    DisI2 (f1', sub p1)
  | BotE  (p1, f1) ->
    let f1' = substitute term prev_var f1
    BotE  (sub p1, f1')
  | ExiE (a1, p1, (v1, p2)) ->
    if v1 = prev_var then ExiE (a1, sub p1, (v1, p2))
    else ExiE (a1, sub p1, (v1,  sub p2))
  | ExiI (f1, p1, t1, v1) -> 
    // P ; Gamma |- P[x'/x] ; x' ; x                  ==>  Exi x.P
    let f1' = 
      if v1 = prev_var then f1
      else substitute term prev_var f1
    let t1' = termSub term prev_var t1
    let v1' = v1//if v1 = prev_var then new_var else v1
    ExiI (f1', sub p1, t1', v1')
  | AllE  (p1, t1) -> AllE (sub p1, termSub term prev_var t1)
  | AllI (((v1, sort), p1), v2) -> 
    if v1 = prev_var then AllI (((v1, sort), p1), v2)
    else AllI (((v1, sort), sub p1), v2)
  | EqE ((f1, v1), p1, p2) -> 
    EqE ((f1, v1), sub p1, sub p2)
  | EqI t1 -> EqI (termSub term prev_var t1)
  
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
  | All (var_name, f') when var_name = var -> f    
  | Exi (var_name, f') when var_name = var -> f
  | All (var_name, f') when occursFreeInTerm var_name term ->
    let var_name' = pickFreeName var_name term f'
    let f'' = substitute (Var var_name') var_name f' // f'' = f'[var_name' / var_name]
    All (var_name', substitute term var f'') // All var_name'. (f''[term / var_name])
  | Exi (var_name, f') when occursFreeInTerm var_name term ->
    let var_name' = pickFreeName var_name term f'
    let f'' = substitute (Var var_name') var_name f'
    Exi (var_name', substitute term var f'')
  | All (var_name, f') -> All (var_name, sub f')
  | Exi (var_name, f') -> Exi (var_name, sub f') 
  | Eq  (t1, t2) -> Eq (termSub term var t1, termSub term var t2)
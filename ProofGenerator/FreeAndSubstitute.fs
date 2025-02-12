module FreeAndSubstitute

open ProofSyntax

let rec freeInFormula var formula =
  let rec ftv term =
    match term with
    | Var var' -> var' <> var
    | Fun (_, terms) -> List.fold (fun b t -> b && (ftv t)) true terms
  let fv = freeInFormula var
  match formula with
  | Top | Bot -> true
  | Neg formula' -> fv formula'
  | Con (formula1, formula2) 
  | Dis (formula1, formula2)
  | Imp (formula1, formula2) -> fv formula1 && fv formula2
  | All (x, _) when x = var -> true 
  | Exi (x, _) when x = var -> true 
  | All (_, formula')
  | Exi (_, formula') -> fv formula'
  | Pred (_, terms) -> true
  | Eq  (term1, term2) -> true

let rec substitute (term : Term) (var : VarName) (f : Formula) : Formula =
  let rec termSub term' =
    match term' with
    | term' when term' = term -> Var var
    | Var var_name -> Var var_name
    | Fun (name, terms) -> Fun (name, List.map termSub terms)
  let sub = substitute term var
  match f with
  | Top -> Top
  | Bot -> Bot
  | Neg f' -> Neg (sub f')
  | Con (f1, f2) -> Con (sub f1, sub f2)
  | Dis (f1, f2) -> Dis (sub f1, sub f2)
  | Imp (f1, f2) -> Imp (sub f1, sub f2)
  | Pred (pred_name, terms) -> Pred (pred_name, List.map termSub terms)
  | All (var_name, f') when (Var var_name) = term -> f
  | Exi (var_name, f')  when (Var var_name) = term -> f
  | All (var_name, f') -> All (var_name, sub f') 
  | Exi (var_name, f') -> Exi (var_name, sub f') 
  | Eq  (t1, t2) -> Eq (termSub t1, termSub t2)
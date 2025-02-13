module FreeAndSubstitute

open ProofSyntax

let rec occursFreeIn var formula =
  let rec ftv term =
    match term with
    | Var var' -> var' = var
    | Fun (_, terms) -> List.fold (fun b t -> b || (ftv t)) false terms
  let fv = occursFreeIn var
  match formula with
  | Top | Bot -> false
  | Neg formula' -> fv formula'
  | Con (f1, f2) 
  | Dis (f1, f2)
  | Imp (f1, f2) -> fv f1 || fv f2
  | All (x, _) | Exi (x, _) when x = var -> false 
  | All (_, f) | Exi (_, f) -> fv f
  | Pred (_, terms) -> List.fold (fun b t -> b || (ftv t)) false terms
  | Eq  (term1, term2) -> (ftv term1) || (ftv term2)

let rec substitute (term : Term) (var : VarName) (f : Formula) : Formula =
  let rec termSub term' =
    match term' with
    | Var var_name when var_name = var -> term
    | Var var_name -> term'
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
  | All (var_name, f') when var_name = var -> f
  | Exi (var_name, f')  when var_name = var -> f
  | All (var_name, f') -> All (var_name, sub f') 
  | Exi (var_name, f') -> Exi (var_name, sub f') 
  | Eq  (t1, t2) -> Eq (termSub t1, termSub t2)
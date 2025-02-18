module OccursFreeIn

open ProofSyntax

let rec occursFreeInTerm var (term : Term) : bool = 
  match term with
  | Var var' -> var' = var
  | Fun (_, terms) -> List.fold (fun b t -> b || (occursFreeInTerm var t)) false terms

and occursFreeIn var formula : bool=
  let ftv = occursFreeInTerm var
  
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


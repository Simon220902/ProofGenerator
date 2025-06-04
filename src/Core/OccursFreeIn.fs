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
  | All ((x, _), _) | Exi ((x, _), _) when x = var -> false 
  | All (_, f) | Exi (_, f) -> fv f
  | Pred (_, terms) -> List.fold (fun b t -> b || (ftv t)) false terms
  | Eq  (term1, term2) -> (ftv term1) || (ftv term2)

let rec freeVarsInTerm term : Set<VarName> =
  match term with
  | Var vn -> Set.singleton vn
  | Fun (_, terms) -> Set.unionMany (List.map freeVarsInTerm terms)

and freeVars formula : Set<VarName> =
  let fv = freeVars
  let ftv = freeVarsInTerm
  match formula with
  | Top | Bot -> Set.empty
  | Neg formula' -> fv formula'
  | Con (f1, f2)
  | Dis (f1, f2)
  | Imp (f1, f2) -> Set.union (fv f1) (fv f2)
  | All ((x, _), f) | Exi ((x, _), f) -> Set.remove x (fv f)
  | Pred (_, terms) -> Set.unionMany (List.map freeVarsInTerm terms)
  | Eq  (term1, term2) -> Set.union (ftv term1) (ftv term2)

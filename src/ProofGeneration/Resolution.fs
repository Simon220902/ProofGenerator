module Resolution

open ProofSyntax
open Skolemization
open CNF
open ProofUtilityFunctions
open Substitute

type Subst = Map<VarName, Term>
let ppLiteral literal : string =
  match literal with
  | Positive (name, terms) -> sprintf "%s%s" name (if terms.Length = 0 then "" else "(" + String.concat ", " (List.map ppTerm terms)) + ")"
  | Negative (name, terms) -> sprintf "¬%s%s" name (if terms.Length = 0 then "" else "(" + String.concat ", " (List.map ppTerm terms)) + ")"
  | Tautology -> "⊤"
  | Absurdity -> "⊥"
let ppClause clause : string =
  String.concat " ∨ " (List.map ppLiteral clause)
let ppClauses (clauses : List<Clause>) : string =
  String.concat " ∧ " (List.map ppClause clauses)
let ppGroundedVariants (groundedVariants : Set<List<Clause>>) : string =
  List.mapi (fun i groundedVariant -> 
    sprintf "Variant %i: %s" i (ppClauses groundedVariant)
  ) (Set.toList groundedVariants)
  |> String.concat "\n"
let rec dropUniQuanti (formula: Formula) : Formula =
        match formula with
        | All (_, f1) -> dropUniQuanti f1
        | _ -> formula

let rec getFunctions f : Set<FunName * arity> =
  let rec getFunctionsFromTerm t : Set<FunName * arity> =
    match t with
    | Fun (f_name, terms) -> Set.add (f_name, terms.Length) (Set.unionMany (List.map getFunctionsFromTerm terms))
    | Var _ -> Set.empty
  match f with
  | Top 
  | Bot -> Set.empty
  | Neg f 
  | All (_, f) 
  | Exi (_, f) -> getFunctions f
  | Con (f1, f2) 
  | Dis (f1, f2) 
  | Imp (f1, f2) -> Set.union (getFunctions f1) (getFunctions f2)
  | Pred (_, terms) -> Set.unionMany (List.map getFunctionsFromTerm terms)
  | Eq (t1, t2) ->  Set.union (getFunctionsFromTerm t1) (getFunctionsFromTerm t2)

let rec constructGroundTerms depth functions : Set<Term> =
  let rec helper i (terms : Set<Term>) : Set<List<Term>>=
    if i <= 1 then
      Set.map (fun t -> [t]) terms
    else
      let rec_call = helper (i - 1) terms
      Set.fold (fun acc t ->
        Set.fold (fun acc terms ->
          Set.add (t::terms) acc
        ) acc rec_call
      ) Set.empty terms
  let combi (f_name : FunName, arity : int) (terms : Set<Term>) : Set<Term> =
    let all_terms_combinations = helper arity terms
    // printfn "arity %i, terms = %A, all_terms_combinations: %A" arity terms all_terms_combinations
    Set.fold (fun acc terms ->
      Set.add (Fun (f_name, terms)) acc
    ) terms all_terms_combinations
  if depth = 0 then 
    let terms = Set.filter (fun (_, arity) -> arity = 0) functions |> Set.map (fun (f_n, arity) -> Fun (f_n, []))
    if terms.Count = 0 then Set.singleton (Fun ("HC", []))
    else terms
  else 
    let rec_set = constructGroundTerms (depth - 1) functions
    Set.fold (fun acc_set (f_name, arity) ->
      Set.union acc_set (combi (f_name, arity) rec_set)
    ) Set.empty (Set.filter (fun (_, arity) -> arity <> 0) functions)

let substituteInLiteral term v_name literal =
  match literal with
  | Positive (pn, terms) -> Positive (pn, List.map (termSub term v_name) terms)
  | Negative (pn, terms) -> Negative (pn, List.map (termSub term v_name) terms)
  | _ -> literal
let substituteInClause term v_name clause =
  List.map (substituteInLiteral term v_name) clause


let clauseSubstitute clause substitution_map =
  Map.fold (fun clause' v_name term ->
    substituteInClause term v_name clause'
  ) clause substitution_map

let rec constructGroundClauseVariants' (variables: List<VarName>) (terms: Set<Term>) (clause : Clause) : Set<Clause> =
  match variables with
  | [] -> Set.singleton clause
  | v_name::rst ->
    Set.fold (fun acc t ->
      let clauses' = substituteInClause t v_name clause
      Set.union acc (constructGroundClauseVariants' rst terms clauses')
    ) Set.empty terms

let rec constructGroundClausesVariants (variables: List<VarName>) (terms: Set<Term>) (clauses : List<Clause>) : Set<List<Clause>> =
  let rec helper (terms : Set<Clause> List) : Set<List<Clause>>=
    match terms with
    | [] -> failwith "There are no clauses so the matrix is empty which is not possible"
    | elm::[] -> Set.map (fun st -> [st]) elm
    | elm::rst ->
      Set.fold (fun acc clause ->
        Set.fold (fun acc clauses ->
          Set.add (clause::clauses) acc
        ) acc (helper rst)
      ) Set.empty elm
  match variables with
  | [] -> Set.singleton clauses
  | v_name::rst ->
    let clauses_sets = List.map (fun clause -> constructGroundClauseVariants' variables terms clause) clauses
    helper clauses_sets

let rec allPermutations lst =
  match lst with
  | [] -> [[]]
  | elm :: rst ->
    List.fold (fun acc map -> acc @ List.map (fun elm2 -> map :: elm2) (allPermutations rst)) [] elm

let constructSubstitutions (variables: List<VarName>) (terms: Set<Term>) : List<Map<VarName, Term>> =
  allPermutations (List.replicate variables.Length (Set.toList terms))
  |> List.map (List.zip variables)
  |> List.map Map.ofList

let constructGroundClausesVariantSubstitutions (variables: List<VarName>) (terms: Set<Term>) (clauses : List<Clause>) : List<List<Clause * Map<VarName, Term>>> =
  let substitutions = constructSubstitutions variables terms
  allPermutations (List.replicate clauses.Length substitutions) // n m -> n elm fra m
  |> List.map (List.zip clauses)
let rec resolveClauses (clause1 : Clause) (clause2 : Clause) : Clause list =
  List.fold (fun acc literal1 ->
    List.fold (fun acc literal2 ->
      if literal1 = negateLiteral literal2 then 
        Set.union (Set.remove literal1 (Set.ofList clause1)) (Set.remove literal2 (Set.ofList clause2))
        |> Set.toList 
        |> fun new_clause -> new_clause::acc
      else acc
    ) acc clause2
  ) [] clause1

let rec resolutionLoop (clauses: Clause list) : bool =
  let rec newClauses clauses acc = 
    match clauses with
    | [] -> acc
    | clause1::rst ->
      List.fold (fun acc clause2 ->
        resolveClauses clause1 clause2 @ acc
      ) acc rst
      |> newClauses rst
  let new_clauses = Set.difference (newClauses clauses [] |> Set.ofList) (clauses |> Set.ofList) |> Set.toList
  if List.isEmpty new_clauses then false
  elif List.exists List.isEmpty new_clauses then true
  else 
    resolutionLoop (clauses @ new_clauses)

let isValid (f: Formula) : Formula * Option<List<Clause * Map<VarName, Term>>> =
    let neg_f = Neg f
    let neg_f_snf = toSNF neg_f
    let clauses = neg_f_snf |> dropUniQuanti |> clausify
    let variables = extractParametersFormula (dropUniQuanti neg_f_snf) |> Set.toList
    // printfn "%s" (ppFormula neg_f_snf)
    let functions = getFunctions neg_f_snf
    let mutable result = None
    let mutable i = 0
    while result = None && i <= 2 do 
      let ground_terms = constructGroundTerms i functions
      // let groundedVariants : Set<List<Clause>> = constructGroundClausesVariants variables ground_terms clauses
      let clauses_substition_lst_lst = constructGroundClausesVariantSubstitutions variables ground_terms clauses
      result <- 
        List.tryFind (fun clauses_substition_lst ->   
          List.map (fun (clause, substitution) -> 
            clauseSubstitute clause substitution
          ) clauses_substition_lst
          |> resolutionLoop
        ) clauses_substition_lst_lst
      i <- i + 1
    neg_f_snf, result

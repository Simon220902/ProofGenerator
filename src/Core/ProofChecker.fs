module ProofChecker
open ProofSyntax
open ProofUtilityFunctions
open OccursFreeIn
open Substitute
open NewNameFunctions

exception CheckingError of string * (Map<AssumpName, Formula>) * Proof * Formula option
exception ConsistencyError of string
exception ProofError of string * Formula

(*
Things to be checked wrt sorts:
- Terms need to for consistency (i.e. infer the sort of a term)
  - This should be done for
    ExiI [DONE]
    AllE [DONE]
    What about EqE (or maybe should be done for all equals in assumptions/succedent?) 
*)

let rec getSort (signature : Signature) (parameters : Map<VarName, Sort>) (term : Term) =
  let (allowed_sorts, pred_fun_arities) = signature
  // match term with
  // | Var v_name ->
  //   match Map.tryFind v_name parameters with
  //   | Some sort when Set.contains sort allowed_sorts -> sort
  //   | Some sort -> raise (ConsistencyError (sprintf "The sort %s gotten for %s is not allowed." sort (ppTerm term)))
  //   | None -> raise (ConsistencyError (sprintf "The variable %s is not an active parameter." v_name))
  // | Fun (f_name, _) ->
  //   match Map.tryFind f_name pred_fun_arities with
  //   | Some (Some sort, _) when Set.contains sort allowed_sorts -> sort
  //   | Some (Some sort, _) -> raise (ConsistencyError (sprintf "The sort %s for the function symbol %s is not allowed." sort f_name))
  //   | Some (None, _) -> raise (ConsistencyError (sprintf "The predicate symbol %s was used as a function symbol" f_name))
  //   | None -> raise (ConsistencyError (sprintf "The function symbol %s was not defined" f_name))
  match term with
  | Var var_name ->
    match Map.tryFind var_name parameters with
    | Some sort when Set.contains sort allowed_sorts -> sort
    | Some sort -> raise (ConsistencyError (sprintf "The sort %s used in %s is not allowed." sort (ppTerm term)))
    | _ -> raise (ConsistencyError (sprintf "Variable %s is not active." var_name))
  | Fun (fn, terms) ->
    match Map.tryFind fn pred_fun_arities with
    | Some (Some sort, sorts) when Set.contains sort allowed_sorts ->
      if sorts.Length = terms.Length then
        List.iter2 (fun sort1 term1 ->
          if sort1 = getSort signature parameters term1 then ()
          else raise (ConsistencyError (sprintf "Function symbol %s's list of sorts does not match the sort of the argument terms %A" fn (String.concat "," (List.map ppTerm terms))))
        ) sorts terms
        sort
      else raise (ConsistencyError (sprintf "Function symbol %s has arity %i but is given %i terms: %s " fn (sorts.Length) terms.Length (ppTerm term)))
    | Some (Some sort, _) -> raise (ConsistencyError (sprintf "The sort %s for the function symbol %s is not allowed." sort fn))
    | Some (None, sorts) -> raise (ConsistencyError (sprintf "The predicate symbol %s was used as a function symbol: %s" fn (ppTerm term)))
    | None -> raise (ConsistencyError (sprintf "Function symbol %s was not defined." fn))

let rec consistentPredFunUse (signature : Signature) (parameters : Map<VarName, Sort>) formula =
  let (allowed_sorts, pred_fun_arities) = signature
  match formula with
  | Top | Bot -> ()
  | Neg f -> consistentPredFunUse signature parameters f
  | All ((x, sort), f)
  | Exi ((x, sort), f) when Set.contains sort allowed_sorts ->
    consistentPredFunUse signature (Map.add x sort parameters) f
  | All ((x, sort), f)
  | Exi ((x, sort), f) ->
    raise (ConsistencyError (sprintf "The sort %s used in %A is not allowed." sort formula))
  | Con (f1, f2)
  | Dis (f1, f2)
  | Imp (f1, f2) ->
    (consistentPredFunUse signature parameters f1) |> ignore
    (consistentPredFunUse signature parameters f2)
  | Pred (pn, terms) -> // Check terms for consistent term usage.
    match Map.tryFind pn pred_fun_arities with
    | Some (None, sorts) -> 
      if sorts.Length = terms.Length then
        List.iter2 (fun sort1 term1 ->
          if sort1 = getSort signature parameters term1 then ()
          else raise (ConsistencyError (sprintf "Predicate symbol %s's list of sorts does not match the arguments terms %s" pn (ppTerm term1)))
        ) sorts terms
        ()
      else raise (ConsistencyError (sprintf "Function symbol %s has arity %i but is given %i terms: %A " pn (sorts.Length) terms.Length (List.map ppTerm terms)))
    | Some (Some sort, _) -> 
      raise (ConsistencyError (sprintf "The function symbol %s was used as a predicate symbol: %s" pn (ppFormula formula)))
    | None ->               
      raise (ConsistencyError (sprintf "Predicate symbol %s was not defined." pn))

  | Eq (t1, t2) ->
    let s1 = getSort signature parameters t1
    let s2 = getSort signature parameters t1
    if s1 <> s2 then raise (ConsistencyError (sprintf "Sort of terms in Equality formula %s does not match %s has sort %A and %s has sort %A " (ppFormula (Eq (t1, t2))) (ppTerm t1) s1 (ppTerm t2) s2 ))
    else ()


let rec cp_consistency classical signature parameters active_assumptions proof = 
  let f = checkProof classical signature parameters active_assumptions proof
  consistentPredFunUse signature parameters f |> ignore
  f

and checkProof classical signature parameters active_assumptions proof : Formula =
  let (allowed_sorts, pred_fun_arities) = signature
  let cp proof = cp_consistency classical signature parameters active_assumptions proof
  
  match proof with
  | Assumption assump_name ->
    match Map.tryFind assump_name active_assumptions with
    | Some assump -> assump
    | None -> raise (CheckingError (sprintf "Assumption %s not active" assump_name, active_assumptions, proof, None))
  | TopI -> Top
  | ConE1 proof ->
    match cp proof with
    | Con (f1, _) -> f1
    | f -> raise (CheckingError ("Antecedent to ConE1 was not a conjuction", active_assumptions, proof, Some f))
  
  | ConE2 proof ->
    match cp proof with
    | Con (_, f2) -> f2
    | f -> raise (CheckingError ("Antecedent to ConE2 was not a conjuction", active_assumptions, proof, Some f))
  
  | ConI (proof1, proof2) -> Con (cp proof1, cp proof2)
  
  | DisE (dis_proof, (assump_name1, proof1), (assump_name2, proof2)) ->
    match cp dis_proof with
    | Dis (f1, f2) ->
      let active_assumptions1 = Map.add assump_name1 f1 active_assumptions //active_assumptions @ [f1]
      let active_assumptions2 = Map.add assump_name2 f2 active_assumptions //@ [f2]
      let f_p1 = cp_consistency classical signature parameters active_assumptions1 proof1
      let f_p2 = cp_consistency classical signature parameters active_assumptions2 proof2
      if f_p1 <> f_p2 then raise (CheckingError (sprintf "The two proofs in DisE did not prove the same formula: %s VS. %s" (ppFormula f_p1) (ppFormula f_p2), active_assumptions, proof, Some f_p1))
      else f_p1
    | f -> raise (CheckingError ("Antecedent to DisE was not a disjuction", active_assumptions, dis_proof, Some f))    
  
  | DisI1 (proof, f2) -> Dis (cp proof, f2)
  
  | DisI2 (f1, proof) -> Dis (f1, cp proof)
  
  | ImpE (proof1, proof2) ->
    match (cp proof1, cp proof2) with
    | (Imp (f1, f2), f3) -> 
      if f1 <> f3 then raise (CheckingError (sprintf "Antecedent to ImpE did not match LHS of implication %s, %s" (ppFormula f1) (ppFormula f3), active_assumptions, proof, Some f3))
      else f2
    | (f, _) -> raise (CheckingError ("Antecedent to ImpE was not an implication", active_assumptions, proof1, Some f))
  
  | ImpI ((assump_name, assump_f), proof) ->
    let active_assumptions' = Map.add assump_name assump_f active_assumptions
    let rhs = cp_consistency classical signature parameters active_assumptions' proof
    Imp (assump_f, rhs)
  
  | NegE (proof1, proof2) ->
    match (cp proof1, cp proof2) with
    | (f1, Neg f2) -> 
      if f1 <> f2 then raise (CheckingError (sprintf "Antecedents to NegE was not a negation of one another (%s, %s)" (ppFormula f1) (ppFormula (Neg f2)), active_assumptions, proof, Some f1))
      else Bot
    | (f, _) -> raise (CheckingError ("Antecedent to NegE was not a negation", active_assumptions, proof2, Some f))
  
  | NegI ((assump_name, assump_f), proof) ->
    let active_assumptions' = Map.add assump_name assump_f active_assumptions
    match (assump_f, cp_consistency classical signature parameters active_assumptions' proof) with
    | (f1, Bot) -> Neg f1
    | (_, not_bot_f) -> raise (CheckingError ("The proof in NegI did not prove Bot", active_assumptions', proof, Some not_bot_f))
  
  | BotE  (bot_proof, f) ->
    match cp bot_proof with
    | Bot -> f
    | not_bot_f -> raise (CheckingError ("Antecedent to BotE was not bottom", active_assumptions, bot_proof, Some not_bot_f))
  
  //| Cut   of Proof * (AssumpName * Formula * Proof)   // Gamma |- A ; Gamma, A |- B ==> B  
  | Cut (proof1, (assump_name, assump_f, proof2)) ->
    match cp proof1 with
    | f1 when f1 = assump_f ->
      let active_assumptions' = Map.add assump_name assump_f active_assumptions
      cp_consistency classical signature parameters active_assumptions' proof2
    | f1 -> raise (CheckingError (sprintf "Antecedent to Cut did not match assumption formula %s, %s" (ppFormula f1) (ppFormula assump_f), active_assumptions, proof1, Some f1))
  // Classic Propositional Rules
  | PBC ((assump_name, assump_f), proof) when classical ->
    match assump_f with
    | Neg (res_f) ->
      let active_assumptions' = Map.add assump_name assump_f active_assumptions
      match cp_consistency classical signature parameters active_assumptions' proof with
      | Bot -> res_f
      | not_bot_f -> raise (CheckingError ("Antecedent to PBC was not bottom", active_assumptions, proof, Some not_bot_f))
    | not_neg_assump -> raise (CheckingError ("Assumption for PBC was not a negation of some formula", active_assumptions, proof, Some not_neg_assump))
  
  | PBC _ -> failwith "Tried using a Classical Logic rule when only allowing Intuitionistic Logic rules."

  // Intuitionistic First-Order Rules
  | ExiE (assump_name, proof1, (x', proof2)) ->
    let f1 = cp proof1
    match f1 with
    | Exi ((x, sort), f) ->
      // x' is not in set of parameters (delta), f.
      match Map.tryFind x' parameters with
      | Some _ -> raise (CheckingError (sprintf "Variable %s was not a fresh variable" x', active_assumptions, proof1, Some f))
      | None ->
        let active_assumptions' = Map.add assump_name (substitute (Var x') x f) active_assumptions
        let parameters' = Map.add x' sort parameters
        cp_consistency classical signature parameters' active_assumptions' proof2
    | not_exi_f -> raise (CheckingError ("Antecedent to ExiE was not an existential quantifier", active_assumptions, proof1, Some not_exi_f))
  
  | ExiI (f', proof, term, x') -> 
    let term_sort = getSort signature parameters term
    let f = cp proof
    if (substitute term x' f') =  f then Exi ((x', term_sort), f') 
    else raise (CheckingError (sprintf "Proof of %A, did not match (%A)[%A/%s]" f f' term x', active_assumptions, proof, Some f))


  | AllE  (proof, term) ->
    match cp proof with
    | All ((x, x_sort), f) -> 
      let term_sort = getSort signature parameters term
      if term_sort <> x_sort then raise (CheckingError (sprintf "The proof %A attemps to replace the variable %s of sort %A with a term of sort %A" proof x x_sort term_sort , active_assumptions, proof, Some f))
      substitute term x f 
    | not_all_f -> raise (CheckingError ("Antecedent to AllE was not a universal quantifier", active_assumptions, proof, Some not_all_f))

  | AllI (((x', x'_sort), proof), x) ->
  
    match Map.tryFind x' parameters with
    | Some _ -> raise (CheckingError (sprintf "Variable %s was not a fresh variable" x', active_assumptions, proof, None))
    | None ->
      if not (Set.contains x'_sort allowed_sorts) then raise (ConsistencyError (sprintf "The sort %s used in %A is not allowed." x'_sort proof))
      let parameters' = Map.add x' x'_sort parameters
      let f = cp_consistency classical signature parameters' active_assumptions proof
      if x <> x' && occursFreeIn x f then raise (CheckingError (sprintf "Variable %s occurs free in %A in antecedents" x f, active_assumptions, proof, Some f))
      All ((x, x'_sort), substitute (Var x) x' f)

  | EqI t -> Eq (t, t)

  | EqE ((x, f'), proof1, proof2) ->
    let f1 = cp proof1
    match f1 with
    | Eq (t1, t2) ->
      let f2 = cp proof2
      if f2 <> substitute t1 x f' then raise (CheckingError (sprintf "Antecedent contained invalid substitutions of the variable x in EqE, expected %s but substituting with %s in substitution formula we get %s" (ppFormula f2) (ppTerm t1) (ppFormula (substitute t1 x f')), active_assumptions, proof, Some f1))
      else substitute t2 x f'
    | not_eq_f -> raise (CheckingError ("Antecedent to EqE was not an equal formula", active_assumptions, proof, Some not_eq_f))

/// Checks the correctness of a ProofSchema.
///
/// ## Parameters
/// - `antecedents`: The proofs antecedents.
/// - `succedent`: The proofs succedent.
/// - `proof`: The proof.
///
/// ## Returns
/// Returns () if the proof is correct else raises an error.
let check classical ((signature, parameters, antecedents, succedent, proof) : ProofSchema) : unit =
  let allowed_sorts, pred_fun_arities = signature
  let consistent_sort_use sort = if not (Set.contains sort allowed_sorts) then raise (ConsistencyError (sprintf "The predicates, function symbols or parameters given uses the sort %s which is not allowed." sort))
  Map.iter (fun _ (sort_opt, sort_list) -> 
    match sort_opt with
    | Some sort -> consistent_sort_use sort
    | None -> ()
    List.iter consistent_sort_use sort_list
  ) pred_fun_arities

  Map.iter (fun _ sort -> 
    consistent_sort_use sort
  ) parameters

  let initial_parameters = parameters
  // We check that the pred/fun symbols are used consistently in the antecedents.
  Map.iter (fun assump_name assump ->
    try
      consistentPredFunUse signature initial_parameters assump
    with
    | ConsistencyError error_msg ->
      raise (ProofError ((sprintf "Assumption \"%s\" has a consistency error: %s" assump_name error_msg),  assump))
  ) antecedents
  let final_formula = cp_consistency classical signature initial_parameters antecedents proof
  if final_formula = succedent then ()
  else //failwithf "ERROR: The proof for the sequent %A |- %A proves: %A" antecedents succedent final_formula
      raise (ProofError (sprintf "The proof of the sequent %s did not prove the succedent but proved %s" (ppSequent antecedents succedent) (ppFormula final_formula),  final_formula))

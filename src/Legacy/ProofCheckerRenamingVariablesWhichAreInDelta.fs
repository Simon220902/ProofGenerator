module ProofChecker
open ProofSyntax
open ProofUtilityFunctions
open OccursFreeIn
open Substitute
open NewNameFunctions

exception CheckingError of string * (Map<AssumpName, Formula>) * Proof * Formula option
exception ConsistencyError of string
exception ProofError of string * Formula


let rec proofSubstituteVariable (prev_var : VarName) (new_var : VarName) (proof : Proof) : Proof =
  let sub = proofSubstituteVariable prev_var new_var
  match proof with
  | Assumption _ | TopI -> proof
  | DisE (p1, (a1, p2), (a2, p3)) -> DisE (sub p1, (a1, sub p2), (a2, sub p3))
  | ConE1 p1 -> ConE1 (sub p1)
  | ConE2 p1 -> ConE2 (sub p1)
  | ConI (p1, p2) -> ConI (sub p1, sub p2)
  | ImpE (p1, p2) -> ImpE (sub p1, sub p2)
  | NegE (p1, p2) -> NegE (sub p1, sub p2)
  | Cut (p1, (a1, f1, p2)) ->
    let f1' = substitute (Var new_var) prev_var f1
    Cut (sub p1, (a1, f1', sub p2))
  | ImpI ((a1, f1), p1) ->
    let f1' = substitute (Var new_var) prev_var f1
    ImpI ((a1, f1'), sub p1)
  | NegI ((a1, f1), p1) ->
    let f1' = substitute (Var new_var) prev_var f1
    NegI ((a1, f1'), sub p1)
  | PBC ((a1, f1), p1) ->
    let f1' = substitute (Var new_var) prev_var f1
    PBC ((a1, f1'), sub p1)
  | DisI1 (p1, f1) ->
    let f1' = substitute (Var new_var) prev_var f1
    DisI1 (sub p1, f1')
  | DisI2 (f1, p1) ->
    let f1' = substitute (Var new_var) prev_var f1
    DisI2 (f1', sub p1)
  | BotE  (p1, f1) ->
    let f1' = substitute (Var new_var) prev_var f1
    BotE  (sub p1, f1')
  | ExiE (a1, p1, (v1, p2)) ->
    if v1 = prev_var then ExiE (a1, sub p1, (v1, p2))
    else ExiE (a1, sub p1, (v1,  sub p2))
  | ExiI (f1, p1, t1, v1) -> 
    // P ; Gamma |- P[x'/x] ; x' ; x                  ==>  Exi x.P
    let f1' = 
      if v1 = prev_var then f1
      else substitute (Var new_var) prev_var f1
    let t1' = termSub (Var new_var) prev_var t1
    let v1' = v1//if v1 = prev_var then new_var else v1
    ExiI (f1', sub p1, t1', v1')
  | AllE  (p1, t1) -> AllE (sub p1, termSub (Var new_var) prev_var t1)
  | AllI ((v1, p1), v2) -> 
    let v2' = if v2 = prev_var then new_var else v2
    if v1 = prev_var then AllI ((v1, p1), v2')
    else AllI ((v1, sub p1), v2')
  | EqE ((f1, v1), p1, p2) -> 
    let f1' = substitute (Var new_var) prev_var f1
    let v1' = if v1 = prev_var then new_var else v1
    let p1' = sub p1
    let p2' = sub p2
    EqE ((f1', v1'), p1', p2')
  | EqI t1 -> EqI (termSub (Var new_var) prev_var t1)
  
let rec consistentPredFunUse pred_fun_arities parameters formula =
  let consistentTermUse term =
    match term with
    | Var var_name ->
      if Set.contains var_name parameters then ()
      else raise (ConsistencyError (sprintf "Variable %s is not active." var_name)) // THIS BREAKS IF IN_ACTIVE!!!
    | Fun (fn, terms) ->
      match Map.tryFind fn pred_fun_arities with
      | Some (FunType, n) when n = terms.Length -> ()
      | Some (FunType, n) -> raise (ConsistencyError (sprintf "Function symbol %s has arity %i but is given %i terms: %s " fn n terms.Length (ppTerm term)))
      | Some (PredType, _) -> raise (ConsistencyError (sprintf "The predicate symbol %s was used as a function symbol: %s" fn (ppTerm term)))
      | None -> raise (ConsistencyError (sprintf "Function symbol %s was not defined." fn))

  match formula with
  | Top | Bot -> ()
  | Neg f -> consistentPredFunUse pred_fun_arities parameters f
  | All (x, f)
  | Exi (x, f) -> consistentPredFunUse pred_fun_arities (Set.add x parameters) f
  | Con (f1, f2)
  | Dis (f1, f2)
  | Imp (f1, f2) ->
    (consistentPredFunUse pred_fun_arities parameters f1) |> ignore
    (consistentPredFunUse pred_fun_arities parameters f2)
  | Pred (pn, terms) -> // Check terms for consistent term usage.
    match Map.tryFind pn pred_fun_arities with
    | Some (PredType, n) when n = terms.Length -> List.iter consistentTermUse terms
    | Some (PredType, n) -> raise (ConsistencyError (sprintf "Predicate symbol %s has arity %i but is given %i terms: %s " pn n terms.Length (ppFormula formula)))
    | Some (FunType, _) ->  raise (ConsistencyError (sprintf "The function symbol %s was used as a predicate symbol: %s" pn (ppFormula formula)))
    | None ->               raise (ConsistencyError (sprintf "Predicate symbol %s was not defined." pn))
  | Eq (t1, t2) ->
    (consistentTermUse t1) |> ignore
    (consistentTermUse t2)

let rec cp_consistency classical pred_fun_arities parameters active_assumptions proof = 
  let f = checkProof classical pred_fun_arities parameters active_assumptions proof
  consistentPredFunUse pred_fun_arities parameters f |> ignore
  f

and checkProof classical pred_fun_arities parameters active_assumptions proof : Formula =
    
  let cp proof = cp_consistency classical pred_fun_arities parameters active_assumptions proof
  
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
      let f_p1 = cp_consistency classical pred_fun_arities parameters active_assumptions1 proof1
      let f_p2 = cp_consistency classical pred_fun_arities parameters active_assumptions2 proof2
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
    let rhs = cp_consistency classical pred_fun_arities parameters active_assumptions' proof
    Imp (assump_f, rhs)
  
  | NegE (proof1, proof2) ->
    match (cp proof1, cp proof2) with
    | (f1, Neg f2) -> 
      if f1 <> f2 then raise (CheckingError (sprintf "Antecedents to NegE was not a negation of one another (%s, %s)" (ppFormula f1) (ppFormula (Neg f2)), active_assumptions, proof, Some f1))
      else Bot
    | (f, _) -> raise (CheckingError ("Antecedent to NegE was not a negation", active_assumptions, proof2, Some f))
  
  | NegI ((assump_name, assump_f), proof) ->
    let active_assumptions' = Map.add assump_name assump_f active_assumptions
    match (assump_f, cp_consistency classical pred_fun_arities parameters active_assumptions' proof) with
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
      cp_consistency classical pred_fun_arities parameters active_assumptions' proof2
    | f1 -> raise (CheckingError (sprintf "Antecedent to Cut did not match assumption formula %s, %s" (ppFormula f1) (ppFormula assump_f), active_assumptions, proof1, Some f1))
  // Classic Propositional Rules
  | PBC ((assump_name, assump_f), proof) when classical ->
    match assump_f with
    | Neg (res_f) ->
      let active_assumptions' = Map.add assump_name assump_f active_assumptions
      match cp_consistency classical pred_fun_arities parameters active_assumptions' proof with
      | Bot -> res_f
      | not_bot_f -> raise (CheckingError ("Antecedent to PBC was not bottom", active_assumptions, proof, Some not_bot_f))
    | not_neg_assump -> raise (CheckingError ("Assumption for PBC was not a negation of some formula", active_assumptions, proof, Some not_neg_assump))
  
  | PBC _ -> failwith "Tried using a Classical Logic rule when only allowing Intuitionistic Logic rules."

  // Intuitionistic First-Order Rules
  | ExiE (assump_name, proof1, (x', proof2)) ->
    let f1 = cp proof1
    match f1 with
    | Exi (x, f) ->
      // x' does not occur in Gamma, f.
      if Set.contains x' parameters then //raise (CheckingError (sprintf "Variable %s was not a fresh variable" x', active_assumptions, proof1, Some f))
        let x'' = pickNewName parameters (x' + "'")
        let proof2' = proofSubstituteVariable x' x'' proof2 //In proof substitute all mentions of x with x'
        let active_assumptions' = Map.add assump_name (substitute (Var x'') x f) active_assumptions
        let parameters' = Set.add x'' parameters
        let f2 = cp_consistency classical pred_fun_arities parameters' active_assumptions' proof2'
        if occursFreeIn x'' f2 then raise (CheckingError (sprintf "Variable %s occurs free in %A in antecedents" x'' f2, active_assumptions, proof2', Some f2))
        else f2
      else
        let active_assumptions' = Map.add assump_name (substitute (Var x') x f) active_assumptions
        let parameters' = Set.add x' parameters
        let f2 = cp_consistency classical pred_fun_arities parameters' active_assumptions' proof2
        if occursFreeIn x' f2 then raise (CheckingError (sprintf "Variable %s occurs free in %A in antecedents" x' f2, active_assumptions, proof2, Some f2))
        else f2
    | not_exi_f -> raise (CheckingError ("Antecedent to ExiE was not an existential quantifier", active_assumptions, proof1, Some not_exi_f))
  
  | ExiI (f', proof, term, x') -> 
    let f = cp proof
    if (substitute term x' f') =  f then Exi (x', f') // Check that term only uses parameters or bound variables
    else raise (CheckingError (sprintf "Proof of %A, did not match (%A)[%A/%s]" f f' term x', active_assumptions, proof, Some f))

  | AllE  (proof, term) ->
    match cp proof with
    | All (x, f) -> substitute term x f // Check that term only uses parameters or bound variables
    | not_all_f -> raise (CheckingError ("Antecedent to AllE was not a universal quantifier", active_assumptions, proof, Some not_all_f))

  | AllI ((x', proof), x) ->
    if Set.contains x' parameters || x' = x then //raise (CheckingError (sprintf "Variable %s was not a fresh variable" x', active_assumptions, proof, None))
      let x'' = pickNewName parameters (x' + "'")
      let parameters' = Set.add x'' parameters
      let proof' = proofSubstituteVariable x' x'' proof //In proof substitute all mentions of x with x'
      let f = cp_consistency classical pred_fun_arities parameters' active_assumptions proof'
      if occursFreeIn x f then raise (CheckingError (sprintf "Variable %s occurs free in %A in antecedents" x f, active_assumptions, proof', Some f))
      All (x, substitute (Var x) x'' f)
    else 
      let parameters' = Set.add x' parameters
      let f = cp_consistency classical pred_fun_arities parameters' active_assumptions proof
      if occursFreeIn x f then raise (CheckingError (sprintf "Variable %s occurs free in %A in antecedents" x f, active_assumptions, proof, Some f))
      All (x, substitute (Var x) x' f)

  | EqI t -> Eq (t, t)

  | EqE ((f', x), proof1, proof2) ->
    let f1 = cp proof1
    match f1 with
    | Eq (t1, t2) ->
      let f2 = cp proof2
      if f2 <> substitute t1 x f' then raise (CheckingError ("Antecedent contained non valid replacements of the variable x in EqE", active_assumptions, proof, Some f1))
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
let check classical ((pred_fun_arities, antecedents, succedent, proof) : ProofSchema) : unit =
  let initial_parameters = Set.unionMany [extractParametersFormulas antecedents; extractParametersProof Set.empty proof; extractParametersFormula succedent] //Map.toList antecedents |> List.map snd |> List.map extractVariables |> Set.unionMany
  // We check that the pred/fun symbols are used consistently in the antecedents.
  (Map.iter (fun assump_name assump ->
    try
      consistentPredFunUse pred_fun_arities initial_parameters assump
    with
    | ConsistencyError error_msg ->
      raise (ProofError ((sprintf "Assumption \"%s\" has a consistency error: %s" assump_name error_msg),  assump))
  ) antecedents) |> ignore
  let final_formula = cp_consistency classical pred_fun_arities initial_parameters antecedents proof
  if final_formula = succedent then ()
  else //failwithf "ERROR: The proof for the sequent %A |- %A proves: %A" antecedents succedent final_formula
      raise (ProofError ("The proof did not prove the sequent but proved",  final_formula))
  
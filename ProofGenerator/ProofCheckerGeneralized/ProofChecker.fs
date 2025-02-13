module ProofChecker
open ProofSyntax

exception CheckingError of string * (Set<Formula>) * Proof * Formula

/// Check whether the variable name x occurs in the formula f
///
/// ## Parameters
/// - `x`: The name of a variable.
/// - `f`: A formula.
///
/// ## Returns
/// True if a variable with name x occurs in the formula f else false.
let rec occurIn x f =
  let rec occurInTerm x = function
    | Var x' -> x = x'
    | Fun (_, terms) -> List.fold (fun b t -> b || occurInTerm x t) false terms
    | Const constName -> false

  match f with
  | Top | Bot -> false
  | Neg f -> occurIn x f
  | Con (f1, f2) | Dis (f1, f2) | Imp (f1, f2) -> (occurIn x f1) || (occurIn x f2)
  | All (x', f) -> x' = x || (occurIn x f)
  | Exi (x', f) -> x' = x || (occurIn x f)
  | Eq  (t1, t2) -> (occurInTerm x t1) || (occurInTerm x t2)
  | Pred (pname, terms) -> List.fold (fun b t -> b || occurInTerm x t) false terms

/// Substitutes term t with term t' in the formula f.
///
/// ## Parameters
/// - `t`: The term being replaced.
/// - `t'`: The term replacing the other.
/// - `f`: A formula.
///
/// ## Returns
/// Returns the formula f with the term t substituted by t'.
let rec substitute t t' f = // If t' is Var x' we assume all occurences of x' is free in f.
  let rec substituteTerm = function
    | t'' when t'' = t -> t'
    | Var x'' -> Var x''
    | Fun (fn, terms) -> Fun (fn, List.map substituteTerm terms)
    | Const c -> Const c

  let sub = substitute t t'
  match f with
  | Top | Bot -> f
  | Neg f' -> Neg (sub f')
  | Con (f1, f2) -> Con (sub f1, sub f2)
  | Dis (f1, f2) -> Dis (sub f1, sub f2)
  | Imp (f1, f2) -> Imp (sub f1, sub f2)
  | Pred (p, terms) -> Pred (p, List.map substituteTerm terms)
  | All (v, f') -> All (v, sub f')
  | Exi (v, f') -> Exi (v, sub f')
  | Eq (t1, t2) -> Eq (substituteTerm t1, substituteTerm t2)

/// Asserts that the term t1 has been correctly replaced by t2 in the formula f'.
///
/// ## Parameters
/// - `t1`: The term being replaced.
/// - `t2'`: The term replacing the other.
/// - `f`: The formula with t1 not replaced by t2.
/// - `f'`: The formula with t1 replaced by t2.
///
/// ## Returns
/// Returns true if the term t1 has been correctly replaced by t2 in the formula f' else false.
let rec validEqE t1 t2 f f' =
  let rec validEqETerm t t' =
    match (t, t') with
    | (t, t') when t1 = t ->
      t' = t1 || t' = t2
    | (Fun (fn, terms), Fun (fn', terms')) ->
      if fn <> fn' then failwith "Function symbols do not match."
      List.fold2 (fun b term1 term2 -> b && (validEqETerm term1 term2)) true terms terms'
    | _ -> true

  let valEq = validEqE t1 t2
  match (f, f') with
  | (Top, Top) | (Bot, Bot) -> true
  | (Neg f1, Neg f1') -> valEq f1 f1'
  | (Con (f1, f2), Con (f1', f2'))
  | (Dis (f1, f2), Dis (f1', f2'))
  | (Imp (f1, f2), Imp (f1', f2')) -> valEq f1 f1' && valEq f2 f2'
  | (Pred (pred, ts), Pred (pred', ts')) when pred = pred' ->
    List.fold2 (fun b term1 term2 -> b && (validEqETerm term1 term2)) true ts ts'
  | (All (x, f1), All (x', f1'))
  | (Exi (x, f1), Exi (x', f1')) when x = x' -> valEq f1 f1'
  | (Eq (t1', t2'), Eq (t1'', t2'')) ->
    (validEqETerm t1' t1'') && (validEqETerm t2' t2'')
  | _ -> failwith "Formulas do not match. When checking EqE."

let rec extractVariables formula =
  let rec extractVariablesTerm term = 
    | Var x -> set x
    | Fun (fn, terms) -> List.map extractVariables terms |> Set.unionMany
  match formula with
  | Top | Bot -> Set.empty
  | Neg f' -> extractVariables f'
  | Con (f1, f2)
  | Dis (f1, f2)
  | Imp (f1, f2) -> Set.union (extractVariables f1) (extractVariables f2)
  | Pred (_, terms)-> List.map extractVariables terms |> Set.unionMany
  | All (var_name, f')
  | Exi (var_name, f') -> Set.add var_name (extractVariables f')
  | Eq  (t1, t2) -> Set.union (extractVariablesTerm t1) (extractVariablesTerm t2)

/// Checks the correctness of a ProofSchema.
///
/// ## Parameters
/// - `antecedents`: The proofs antecedents.
/// - `succedent`: The proofs succedent.
/// - `proof`: The proof.
///
/// ## Returns
/// Returns () if the proof is correct else raises an error.
(*
let check ((antecedents, succedent, proof) : ProofSchema) : unit =
  let initially_active_variables =  List.map extractVariables antecedents |> Set.unionMany
  let rec checkProof active_variables active_assumptions proof : Formula =
    let cp = checkProof active_variables active_assumptions
    match proof with
    | Assumption assump_index ->
      match List.tryItem assump_index active_assumptions with
      | Some assump ->
        if assump = succedent || succedent = Placeholder then assump
        else raise (CheckingError (sprintf "Assumption at index %i does not match succedent" assump_index, active_assumptions, proof, succedent))
      | None -> raise (CheckingError (sprintf "Assumption at index %i not active" assump_index, active_assumptions, proof, succedent))
    | ConE1 proof ->
      match cp (Con (succedent, Placeholder)) proof with
      | Con (f1, _) -> f1
      | f -> raise (CheckingError ("Antecedent to ConE1 was not a conjuction", active_assumptions, proof, f))
    | ConE2 proof ->
      match cp (Con (Placeholder, succedent)) proof with
      | Con (_, f2) -> f2
      | f -> raise (CheckingError ("Antecedent to ConE2 was not a conjuction", active_assumptions, proof, f))
    | ConI (proof1, proof2) ->
      match succedent with
      | Con (suc1, suc2) ->
        Con (cp suc1 proof1, cp suc2 proof2)
      | f -> failwithf "Succedent should be Con: %s" (ppFormula f)
    | DisE (dis_proof, proof1, proof2) ->
      match cp (Dis (Placeholder, Placeholder)) dis_proof with
      | Dis (f1, f2) ->
        let active_assumptions1 = Set.add f1 active_assumptions
        let active_assumptions2 = Set.add f2 active_assumptions
        let f_p1 = checkProof active_assumptions1 succedent proof1
        let f_p2 = checkProof active_assumptions2 succedent proof2
        if f_p1 <> f_p2 then raise (CheckingError (sprintf "The two proofs in DisE did not prove the same formula: %s VS. %s" (ppFormula f_p1) (ppFormula f_p2), active_assumptions, proof, f_p1))
        else f_p1
      | f -> raise (CheckingError ("Antecedent to DisE was not a disjuction", active_assumptions, dis_proof, f))    
    | DisI1 (proof) ->
      match succedent with
      | Dis (f1, f2) -> Dis (cp f1 proof, f2)
      | not_dis_f -> failwithf "Succedent should be Dis: %s" (ppFormula not_dis_f)
    | DisI2 (proof) -> 
      match succedent with
      | Dis (f1, f2) -> Dis (f1, cp f2 proof)
      | not_dis_f -> failwithf "Succedent should be Dis: %s" (ppFormula not_dis_f)
    | ImpE (proof1, proof2) ->
      match (cp (Imp (Placeholder, succedent)) proof1, cp Placeholder proof2) with
      | (Imp (f1, f2), f3) -> 
        if f1 <> f3 then raise (CheckingError ("Antecedent to ImpE did not match LHS of implication", active_assumptions, proof, f3))
        else f2
      | (f, _) -> raise (CheckingError ("Antecedent to ImpE was not an implication", active_assumptions, proof1, f))
    | ImpI (assump, proof) ->
      match succedent with
      | Imp (_, suc2) ->
        let active_assumptions' = Set.add assump active_assumptions
        let rhs = checkProof active_assumptions' suc2 proof
        Imp (assump, rhs)
      | not_imp_f -> failwithf "Succedent should be Imp: %s" (ppFormula not_imp_f)
    | NegE (proof1, proof2) ->
      match (cp proof1, cp proof2) with
      | (f1, Neg f2) -> 
        if f1 <> f2 then raise (CheckingError ("Antecedents to NegE was not a negation of one another", active_assumptions, proof, f1))
        else Bot
      | (f, _) -> raise (CheckingError ("Antecedent to NegE was not a negation", active_assumptions, proof2, f))
    | NegI (assump, proof) ->
      let active_assumptions' = Set.add assump active_assumptions
      match (assump, checkProof active_assumptions' proof) with
      | (f1, f2) -> 
        if Bot <> f2 then raise (CheckingError ("The proof in NegI did not prove Bot", active_assumptions', proof, f2))
        else Neg f1
    | BotE  (bot_proof, f) ->
      match cp bot_proof with
      | Bot -> f
      | not_bot_f -> raise (CheckingError ("Antecedent to BotE was not bottom", active_assumptions, bot_proof, not_bot_f))
    
    // Classic Propositional Rules
    //| LEM f -> Dis (f, Neg f)
    | PBC (assump, proof) ->
      match assump with
      | Neg (res_f) ->
        let active_assumptions' = Set.add assump active_assumptions
        match checkProof active_assumptions' proof with
        | Bot -> res_f
        | not_bot_f -> raise (CheckingError ("Antecedent to PBC was not bottom", active_assumptions, proof, not_bot_f))
      | not_neg_assump -> raise (CheckingError ("Assumption for PBC was not a negation of some formula", active_assumptions, proof, not_neg_assump))
    // | MT (proof1, proof2) -> 
    //   let f1 = cp proof1
    //   match f1 with
    //   | Imp (f1L, f1R) -> 
    //     let f2 = cp proof2
    //     if Neg f1R <> f2 then raise (CheckingError ("Antecedent to MT was not the negation of the LHS of the implication", active_assumptions, proof2, f2))
    //     else Neg f1L
    //   | not_imp_f -> raise (CheckingError ("Antecedent to MT was not an implication", active_assumptions, proof1, not_imp_f))
    // | DblNegI proof -> 
    //   let f = cp proof
    //   Neg (Neg f)
    // | DblNegE proof ->
    //   match cp proof with
    //   | Neg (Neg f) -> f
    //   | not_dbl_neg_f -> raise (CheckingError ("Antecedent to DblNegE was not a double negated formula", active_assumptions, proof, not_dbl_neg_f))

    // Intuitionistic First-Order Rules
    | ExiE (proof1, (x', proof2)) ->
      let f1 = cp proof1
      match f1 with
      | Exi (x, f) ->
        // x' does not occur in Gamma, f.
        if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A" x' f, active_assumptions, proof1, f))
        Set.iter (fun f -> if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x' f, active_assumptions, proof1, f))) active_assumptions
        
        let active_assumptions' = Set.add (substitute (Var x) (Var x') f) active_assumptions
        let f2 = checkProof active_assumptions' proof2
        // x' does not occur in f2.
        if occurIn x' f2 then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x' f2, active_assumptions, proof2, f2))
        else f2
      | not_exi_f -> raise (CheckingError ("Antecedent to ExiE was not an existential quantifier", active_assumptions, proof1, not_exi_f))
    | ExiI (proof, term, x') -> 
      let f = cp proof
      if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A" x' f, active_assumptions, proof, f))
      Exi (x', substitute term (Var x') f)
    | AllE  (proof, term) ->
      match cp proof with
      | All (x, f) -> substitute (Var x) term f // ?? Should we check whether x is free in term? or what?
      | not_all_f -> raise (CheckingError ("Antecedent to AllE was not a universal quantifier", active_assumptions, proof, not_all_f))
    | AllI ((x', proof), x) ->
      let f = cp proof
      Set.iter (fun f -> if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x' f, active_assumptions, proof, f))) active_assumptions
      if occurIn x f then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x f, active_assumptions, proof, f))
      All (x, substitute (Var x') (Var x) f)
    | EqI t ->

      Eq (t, t)
    | EqE (proof1, proof2, f) -> 
      let f1 = cp proof1
      match f1 with
      | Eq (t1, t2) ->
        let f2 = cp proof2
        if validEqE t1 t2 f f2 then f
        else raise (CheckingError ("Succedent contained non valid replacements of terms in EqE", active_assumptions, proof, f1))
      | not_eq_f -> raise (CheckingError ("Antecedent to EqE was not an equal formula", active_assumptions, proof, not_eq_f))
  
  let final_formula = checkProof antecedents proof
  if final_formula = succedent then ()
  else failwithf "ERROR: The proof for the sequent %A |- %A proves: %A" antecedents succedent final_formula
*)



















//////////////////////////////////////////////
let check ((antecedents, succedent, proof) : ProofSchema) : unit =
  let initially_active_variables =  List.map extractVariables antecedents |> Set.unionMany
  let rec checkProof active_variables active_assumptions proof : Formula =
    let cp = checkProof active_variables active_assumptions
    match proof with
    | Assumption assump_index ->
      match List.tryItem assump_index active_assumptions with
      | Some assump -> assump
      | None -> raise (CheckingError (sprintf "Assumption at index %i not active" assump_index, active_assumptions, proof, Placeholder))
    | ConE1 proof ->
      match cp proof with
      | Con (f1, _) -> f1
      | f -> raise (CheckingError ("Antecedent to ConE1 was not a conjuction", active_assumptions, proof, f))
    | ConE2 proof ->
      match cp proof with
      | Con (_, f2) -> f2
      | f -> raise (CheckingError ("Antecedent to ConE2 was not a conjuction", active_assumptions, proof, f))
    | ConI (proof1, proof2) -> Con (cp proof1, cp proof2)
    | DisE (dis_proof, proof1, proof2) ->
      match cp dis_proof with
      | Dis (f1, f2) ->
        let active_assumptions1 = Set.add f1 active_assumptions
        let active_assumptions2 = Set.add f2 active_assumptions
        let f_p1 = checkProof active_assumptions1 proof1
        let f_p2 = checkProof active_assumptions2 proof2
        if f_p1 <> f_p2 then raise (CheckingError (sprintf "The two proofs in DisE did not prove the same formula: %s VS. %s" (ppFormula f_p1) (ppFormula f_p2), active_assumptions, proof, f_p1))
        else f_p1
      | f -> raise (CheckingError ("Antecedent to DisE was not a disjuction", active_assumptions, dis_proof, f))    
    | DisI1 (proof) -> Dis (cp proof, Placeholder)
    | DisI2 (proof) -> Dis (Placeholder, cp proof)
    | ImpE (proof1, proof2) ->
      match (cp proof1, cp proof2) with
      | (Imp (f1, f2), f3) -> 
        if f1 <> f3 then raise (CheckingError ("Antecedent to ImpE did not match LHS of implication", active_assumptions, proof, f3))
        else f2
      | (f, _) -> raise (CheckingError ("Antecedent to ImpE was not an implication", active_assumptions, proof1, f))
    | ImpI (assump, proof) ->
      let active_assumptions' = active_assumptions@[assump]
      let rhs = checkProof active_assumptions' proof
      Imp (assump, rhs)
    | NegE (proof1, proof2) ->
      match (cp proof1, cp proof2) with
      | (f1, Neg f2) -> 
        if f1 <> f2 then raise (CheckingError ("Antecedents to NegE was not a negation of one another", active_assumptions, proof, f1))
        else Bot
      | (f, _) -> raise (CheckingError ("Antecedent to NegE was not a negation", active_assumptions, proof2, f))
    | NegI (assump, proof) ->
      let active_assumptions' = active_assumptions@[assump]
      match (assump, checkProof active_assumptions' proof) with
      | (f1, f2) -> 
        if Bot <> f2 then raise (CheckingError ("The proof in NegI did not prove Bot", active_assumptions', proof, f2))
        else Neg f1
    | BotE  (bot_proof, f) ->
      match cp bot_proof with
      | Bot -> f
      | not_bot_f -> raise (CheckingError ("Antecedent to BotE was not bottom", active_assumptions, bot_proof, not_bot_f))
    
    // Classic Propositional Rules
    | PBC (assump, proof) ->
      match assump with
      | Neg (res_f) ->
        let active_assumptions' = active_assumptions@[assump]
        match checkProof active_assumptions' proof with
        | Bot -> res_f
        | not_bot_f -> raise (CheckingError ("Antecedent to PBC was not bottom", active_assumptions, proof, not_bot_f))
      | not_neg_assump -> raise (CheckingError ("Assumption for PBC was not a negation of some formula", active_assumptions, proof, not_neg_assump))

    // Intuitionistic First-Order Rules
    | ExiE (proof1, (x', proof2)) ->
      let f1 = cp proof1
      match f1 with
      | Exi (x, f) ->
        // x' does not occur in Gamma, f.
        if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A" x' f, active_assumptions, proof1, f))
        Set.iter (fun f -> if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x' f, active_assumptions, proof1, f))) active_assumptions
        
        let active_assumptions' = active_assumptions@[(substitute (Var x) (Var x') f)]
        let f2 = checkProof active_assumptions' proof2
        // x' does not occur in f2.
        if occurIn x' f2 then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x' f2, active_assumptions, proof2, f2))
        else f2
      | not_exi_f -> raise (CheckingError ("Antecedent to ExiE was not an existential quantifier", active_assumptions, proof1, not_exi_f))
    | ExiI (proof, term, x') -> 
      let f = cp proof
      if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A" x' f, active_assumptions, proof, f))
      Exi (x', substitute term (Var x') f)
    | AllE  (proof, term) ->
      match cp proof with
      | All (x, f) -> substitute (Var x) term f // ?? Should we check whether x is free in term? or what?
      | not_all_f -> raise (CheckingError ("Antecedent to AllE was not a universal quantifier", active_assumptions, proof, not_all_f))
    | AllI ((x', proof), x) ->
      let f = cp proof
      Set.iter (fun f -> if occurIn x' f then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x' f, active_assumptions, proof, f))) active_assumptions
      if occurIn x f then raise (CheckingError (sprintf "Variable %s was not free in %A in antecedents" x f, active_assumptions, proof, f))
      All (x, substitute (Var x') (Var x) f)
    | EqI t -> Eq (t, t)
    | EqE (proof1, proof2, f) -> 
      let f1 = cp proof1
      match f1 with
      | Eq (t1, t2) ->
        let f2 = cp proof2
        if validEqE t1 t2 f f2 then f
        else raise (CheckingError ("Succedent contained non valid replacements of terms in EqE", active_assumptions, proof, f1))
      | not_eq_f -> raise (CheckingError ("Antecedent to EqE was not an equal formula", active_assumptions, proof, not_eq_f))
  
  let final_formula = checkProof antecedents proof
  if final_formula = succedent then ()
  else failwithf "ERROR: The proof for the sequent %A |- %A proves: %A" antecedents succedent final_formula

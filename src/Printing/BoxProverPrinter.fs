module BoxProverPrinter

open ProofSyntax
open OccursFreeIn
open Substitute
open ProofChecker
open BoxProofSyntax

let rec getAllVariables formula =
  let rec getAllVariablesTerm term =
    match term with
    | Var v -> Set.singleton v
    | Fun (_, terms) -> Set.unionMany (List.map getAllVariablesTerm terms)
  match formula with
  | Top_b | Bot_b -> Set.empty
  | Neg_b f -> getAllVariables f
  | All_b (x, f) | Exi_b (x, f) -> Set.remove x (getAllVariables f)
  | Con_b (f1, f2)
  | Dis_b (f1, f2)
  | Imp_b (f1, f2) -> Set.union (getAllVariables f1) (getAllVariables f2)
  | Pred_b (_, terms) -> Set.unionMany (List.map getAllVariablesTerm terms)
  
  | Eq_b (term1, term2) -> Set.union (getAllVariablesTerm term1) (getAllVariablesTerm term2)
  | Variable_b _
  | Unknown -> failwith "Replacement formula was variable_b or unknown formula?"

let replacementFormula eq f f' : VarName*Formula_b =
  let (t1, t2) = match eq with Eq_b (t1, t2) -> (t1, t2) | _ -> failwithf "Argument eq in replacementFormula needs to be an equal formula but was %s" (ppFormula_b eq)

  let replacement_variable =
    let used_variables = Set.unionMany (List.map getAllVariables [eq; f; f'])
    let rec find_repacement_var name =
      if Set.contains name used_variables then find_repacement_var (name + "'")
      else name
    find_repacement_var "r"
  
  let rec make_replacement_formula f f' =
    let rec make_replacement_term t t' =
      match (t, t') with
      | _ when t = t' -> t
      | _ when t = t1 && t' = t2 -> Var replacement_variable
      | (Fun (fn, terms), Fun (fn', terms')) -> Fun (fn, List.map2 make_replacement_term terms terms')
      | _ -> failwith "None of the cases in make_replacement_term matched."
    let mrf = make_replacement_formula
    match (f, f') with
    | _ when f = f' -> f
    | (Neg_b f1, Neg_b f1') -> Neg_b (mrf f1 f1')
    | (Con_b (f1, f2), Con_b (f1', f2')) -> Con_b (mrf f1 f1', mrf f2 f2')
    | (Dis_b (f1, f2), Dis_b (f1', f2')) -> Dis_b (mrf f1 f1', mrf f2 f2')
    | (Imp_b (f1, f2), Imp_b (f1', f2')) -> Imp_b (mrf f1 f1', mrf f2 f2')
    | (All_b (x, f), All_b (x', f')) when Var x = t1 -> All_b (x, f)
    | (Exi_b (x, f), Exi_b (x', f')) when Var x = t1 -> Exi_b (x, f)
    | (All_b (x, f), All_b (x', f')) -> All_b (x, mrf f f')
    | (Exi_b (x, f), Exi_b (x', f')) -> Exi_b (x, mrf f f')
    | (Pred_b (pn, terms), Pred_b (pn', terms')) ->  Pred_b (pn, List.map2 make_replacement_term terms terms')
    | (Eq_b (t1_, t2_), Eq_b (t1_', t2_')) -> Eq_b (make_replacement_term t1_ t1_', make_replacement_term t2_ t2_')
    | _ -> failwithf "The formulas did not match any case in make_replacement_formula | f = %s | f' = %s" (ppFormula_b f) (ppFormula_b f')

  (replacement_variable, make_replacement_formula f f')

let rec ppBoxProverFormula  (formula : Formula_b) : string =
  let pp = ppBoxProverFormula
  let rec ppTerms = function
    | Var vn -> vn
    | Fun (fn, terms) -> sprintf "(%s %s)" fn (String.concat " " (List.map ppTerms terms))
  match formula with
  | Top_b -> "top"
  | Bot_b -> "bot"
  | Neg_b f -> sprintf "~ %s" (pp f)
  | Con_b (f1, f2) -> sprintf "(%s /\\ %s)" (pp f1) (pp f2)
  | Dis_b (f1, f2) -> sprintf "(%s \\/ %s)" (pp f1) (pp f2)
  | Imp_b (f1, f2) -> sprintf "(%s => %s)" (pp f1) (pp f2)
  | Pred_b (pn, terms) -> sprintf "(%s %s)" pn (String.concat " " (List.map ppTerms terms))
  | All_b (v, f) -> sprintf "(all ([%s] %s))" v (pp f)
  | Exi_b (v, f) -> sprintf "(exi ([%s] %s))" v (pp f)
  | Eq_b  (t1, t2) -> sprintf "%s == %s" (ppTerm t1) (ppTerm t2)
  | Variable_b v -> sprintf "var[%s]" v
  | Unknown -> "_"

(*

For the rules exi_i and all_e we need to extract the term that has been substituted in instead.

%abbrev
proof_Exercise_2_3_7_c : {P : term -> term -> prop}
    proof ( (exi ([x] (all ([y] (P x y))))) , |- (all ([y] (exi ([x] (P x y))))) ) =
[P]
(exi ([x] (all ([y] (P x y)))))      premise; [l1]
(
  var[x'] (all ([y] (P x' y)))      assumption; [l3]
  
  (P x' y')      by all_e l2 ; [l4] // Like here


  (exi ([x] (P x y')))      by exi_i l3 ; [l5] // And here
  (all ([y] (exi ([x] (P x y)))))      by all_i l4 
);[l6]
(all ([y] (exi ([x] (P x y)))))      by exi_e l1 l5 .

Also use of the already "used" assumptions needs to be through copies of lines where they are introduced

*)
// First item where it is substituted will be returned!
let rec findTermOfVarSubstitution var var_formula term_formula : Term option  =
  let rec findTermOfVarSubstitutionTerm var_term term_term =
    match var_term with
    | Var vn when vn = var -> Some term_term
    | Var _ -> None
    | Fun (fn, terms) ->
      match term_term with
      | Fun (_, term_terms) ->
        List.fold2 (fun opt var_t term_t ->
                    match opt with
                    | Some _ -> opt
                    | None -> findTermOfVarSubstitutionTerm var_t term_t) None terms term_terms
      | _ -> failwithf "Terms did not match in findTermOfVarSubstitution"
  match (var_formula, term_formula) with
  | (Top_b, Top_b) | (Bot_b, Bot_b) -> None
  | (Con_b (var_f1, var_f2), Con_b (term_f1, term_f2))
  | (Dis_b (var_f1, var_f2), Dis_b (term_f1, term_f2))
  | (Imp_b (var_f1, var_f2), Imp_b (term_f1, term_f2)) ->
    match findTermOfVarSubstitution var var_f1 term_f1 with
    | Some t -> Some t
    | None -> findTermOfVarSubstitution var var_f2 term_f2
  | (All_b (var_v, _), All_b (term_v, _)) 
  | (Exi_b (var_v, _), Exi_b (term_v, _))  when var_v = var -> None
  | (All_b (_, var_f), All_b (_, term_f)) 
  | (Exi_b (_, var_f), Exi_b (_, term_f))
  | (Neg_b var_f, Neg_b term_f) -> findTermOfVarSubstitution var var_f term_f
  | (Pred_b (_, var_terms), Pred_b (_, term_terms)) ->
    List.fold2 (fun opt var_t term_t ->
            match opt with
            | Some _ -> opt
            | None -> findTermOfVarSubstitutionTerm var_t term_t) None var_terms term_terms
  | (Eq_b (var_t1, var_t2), Eq_b (term_t1, term_t2)) ->
    match findTermOfVarSubstitutionTerm var_t1 term_t1 with
    | None -> findTermOfVarSubstitutionTerm var_t2 term_t2
    | Some t -> Some t
  | _ -> failwithf "Formulas did not match in findTermOfVarSubstitution %s vs. %s" (ppBoxProverFormula var_formula) (ppBoxProverFormula term_formula)

let ppBoxProver proof_name (proof_schema : ProofSchema) =
  let ((allowed_sorts, pred_fun_arities), parameters, antecedents, succedent, proof) = proof_schema
  let universal_replacement_var = NewNameFunctions.findFreeBaseName (parameters |> Map.toList |> List.map fst |> Set.ofList) "universal_replacement_term"
  let universal_replacement_term = Var universal_replacement_var
  let mutable universal_replacement_term_used = false
  let box_proof = makeBoxProof proof_schema
  let ppIndent i = String.replicate i "  "
  let ppInterval (lnr1,lnr2) = sprintf "l%i" lnr2
  let rindent = ppIndent 3
  let ppF = ppBoxProverFormula
  let ppProofLine line_ending ((i, f, r) : (indent * Formula_b * Rule)) =
    let lindent = ppIndent i
    //  top               by top_i ; [l0]
    match r with
    | Premise_b -> sprintf "%s%s%spremise%s" lindent (ppF f) rindent line_ending  //left_indent formula right_indent rule line_number
    | Assumption_b -> sprintf "%s%s%sassumption%s" lindent (ppF f) rindent line_ending
    | Variable_intro -> sprintf "%s%s" lindent (ppF f)
    | TopI_b -> sprintf "%s%s%sby top_i %s" lindent (ppF f) rindent line_ending
    | ConE1_b lnr -> sprintf "%s%s%sby con_e1 l%i %s" lindent (ppF f) rindent lnr line_ending
    | ConE2_b lnr -> sprintf "%s%s%sby con_e2 l%i %s" lindent (ppF f) rindent lnr line_ending
    | ConI_b  (lnr1, lnr2) -> sprintf "%s%s%sby con_i l%i l%i %s" lindent (ppF f) rindent lnr1 lnr2 line_ending
    | DisE_b  (lnr, box1, box2) -> sprintf "%s%s%sby dis_e l%i %s %s %s" lindent (ppF f) rindent lnr (ppInterval box1) (ppInterval box2) line_ending
    | DisI1_b lnr -> sprintf "%s%s%sby dis_i1 l%i %s" lindent (ppF f) rindent lnr line_ending
    | DisI2_b lnr -> sprintf "%s%s%sby dis_i2 l%i %s" lindent (ppF f) rindent lnr line_ending
    | ImpE_b  (lnr1, lnr2) -> sprintf "%s%s%sby imp_e l%i l%i %s" lindent (ppF f) rindent lnr2 lnr1 line_ending
    | ImpI_b  box -> sprintf "%s%s%sby imp_i %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
    | NegE_b  (lnr1, lnr2) -> sprintf "%s%s%sby neg_e l%i l%i %s" lindent (ppF f) rindent lnr1 lnr2 line_ending
    | NegI_b  box -> sprintf "%s%s%sby neg_i %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
    | BotE_b  lnr -> sprintf "%s%s%sby bot_e l%i %s" lindent (ppF f) rindent lnr line_ending
    | Cut_b (lnr, box) ->
      let (_, A_formula, _)  = box_proof[lnr-1]
      let imp_i_line_name = sprintf "l%i_imp_i" lnr
      let imp_i_line_ending = sprintf "; [%s]\n" imp_i_line_name
      let imp_i_line = sprintf "%s%s%sby imp_i %s %s" lindent (ppF (Imp_b (A_formula, f))) rindent (ppInterval box) imp_i_line_ending
      let imp_e_line = sprintf "%s%s%sby imp_e l%i %s %s" lindent (ppF f) rindent lnr imp_i_line_name line_ending
      sprintf "%s%s" imp_i_line imp_e_line
    // // Classic Propositional Rules
    | PBC_b box -> sprintf "%s%s%sby pbc %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
    // // Intuitionistic First-Order Rules
    | ExiE_b (lnr, box) -> sprintf "%s%s%sby exi_e l%i %s %s" lindent (ppF f) rindent lnr (ppInterval box) line_ending
    | ExiI_b lnr ->
      let (var, var_formula) =
          match f with
          | Exi_b (v, f) -> (v, f)
          | _ -> failwith "Formula for ExiI was not existential quantifier"
      let (_, term_formula, _) = box_proof[lnr-1]
      let replacement_term =
        match findTermOfVarSubstitution var var_formula term_formula with
        | Some t -> t
        | None -> 
          universal_replacement_term_used <- true
          universal_replacement_term//failwithf "Could not find replacement term for l%i" lnr
      sprintf "%s%s%sby exi_i %s l%i %s" lindent (ppF f) rindent (ppTerm replacement_term) lnr line_ending
    | AllE_b lnr ->
      let (var, var_formula) =
        match box_proof[lnr-1] with
        | (_, All_b (v, f), _) -> (v, f)
        | (_, f, _) -> failwithf "Formula %s for AllE was not universal quantifier" (ppF f)
      let replacement_term =
        match findTermOfVarSubstitution var var_formula f with
        | Some t -> t
        | None -> 
          universal_replacement_term_used <- true
          universal_replacement_term//failwithf "Could not find replacement term for l%i, var=%s, var_formula=%s, f=%s" lnr var (ppBoxProverFormula var_formula) (ppBoxProverFormula f)
      sprintf "%s%s%sby all_e %s l%i %s" lindent (ppF f) rindent (ppTerm replacement_term) lnr line_ending
    | AllI_b box -> sprintf "%s%s%sby all_i %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
    | EqI_b -> sprintf "%s%s%sby eq_i %s" lindent (ppF f) rindent line_ending
    | EqE_b (lnr1, lnr2) ->
      let (_, eq, _) = box_proof[lnr1-1]
      let (_, f_before, _) = box_proof[lnr2-1]
      let f_after = f
      let (replacement_variable, replacement_formula) = replacementFormula eq f_before f_after
      sprintf "%s%s%sby eq_e ([%s] %s) l%i l%i %s" lindent (ppF f) rindent replacement_variable (ppF replacement_formula) lnr2 lnr1 line_ending
    | Copy lnr -> sprintf "%s%s%sby copy l%i %s" lindent (ppF f) rindent lnr line_ending

  // %abbrev
  // fromDistr1 : {phi1}{phi2}{psi}
  //   proof ((phi1 \/ psi) /\ (phi2 \/ psi) , |- (phi1 /\ phi2) \/ psi) =
  // [phi1][phi2][psi]
  // I made functions in boxprover by adding {f : term -> term -> term} on the top
  // and whenever you need to use it write the function f(x,y) is f x y.
  // Example all ([x] (all ([y] (all ([z] (f (f x y) z) == f x (f y z)))))) is ∀x ∀y ∀z f(f(x, y), z) = f(x, f(y, z))
  //==   : term -> term -> prop.
  let antecedents_b = List.map convert (Map.toList antecedents |> List.map snd)
  let succedent_b = convert succedent
  // let all_variables =
  //   (Set.unionMany (List.map getAllVariables antecedents_b))
  //   |> Set.union (getAllVariables succedent_b)
  let (top_lines, bottom_lines) = findBoxLines box_proof
  let folder (s : string) ((index, (indent, formula, rule)) : (int * (int * Formula_b * Rule))) : string =
    let s : string =
      if List.contains index top_lines
      then sprintf "%s%s(\n" s (ppIndent (indent-1))
      else s
    let line_ending : string =
      if index = box_proof.Length-1 then ".\n"
      else
        if List.contains index bottom_lines
        then sprintf "\n%s);[l%i]\n" (ppIndent (indent-1)) (index+1)
        else sprintf "; [l%i]\n" (index+1)

    let proof_line : string = ppProofLine line_ending (indent, formula, rule)
    sprintf "%s%s" s proof_line
  
  let proof_string_without_preable = List.fold folder "" (List.indexed box_proof)

  let term_arity arity = String.replicate arity "term -> "
  let pred_to_boxprover pn arity =
    sprintf "{%s : %sprop}" pn (term_arity arity)
  let fun_to_boxprover fn arity =
    sprintf "{%s : %sterm}" fn (term_arity arity)
  let parameters = 
    if universal_replacement_term_used then
      Map.add universal_replacement_var "Uni" parameters
    else parameters
  let parameter_strings = Map.fold (fun s p _ -> Set.add p s) Set.empty parameters
  let vars_curly_brackets = String.concat "" (Set.map (sprintf "{%s}") parameter_strings) //all_variables)
  let vars_square_brackets = String.concat "" (Set.map (sprintf "[%s]") parameter_strings) //all_variables)
  let pred_fun_curly_brackets =
    List.map (fun (n, (sort_opt, sort_lst: List<Sort>)) ->
                match sort_opt with
                | None -> pred_to_boxprover n sort_lst.Length         
                | Some _ -> fun_to_boxprover n sort_lst.Length   
    ) (Map.toList pred_fun_arities)
    |> String.concat ""
  let pred_fun_square_brackets =
    List.map fst (Map.toList pred_fun_arities)
    |> List.map (sprintf "[%s]")
    |> String.concat ""
  let curly_brackets_str = vars_curly_brackets + pred_fun_curly_brackets
  let square_brackets_str = vars_square_brackets + pred_fun_square_brackets
  let antecedents_str =
    if antecedents_b.Length > 0 then sprintf "%s ," (String.concat " , " (List.map ppBoxProverFormula antecedents_b))
    else ""
  let succedent_str = ppBoxProverFormula succedent_b  
  let preamble : string = sprintf "%sabbrev\n%s : %s\n    proof ( %s |- %s ) =\n%s\n" "%" proof_name curly_brackets_str antecedents_str succedent_str square_brackets_str

  preamble + proof_string_without_preable
  // List.fold (fun (s : string) ((index, (indent, formula, rule)) : (int * (int * Formula_b * Rule))) ->
  //             let s : string =
  //               if List.contains index top_lines
  //               then sprintf "%s\n%s(" s (ppIndent indent)
  //               else s
  //             let line_ending : string =
  //               if List.contains index bottom_lines
  //               then sprintf "\n%s);[l%i]" (ppIndent indent) (index+1)
  //               else sprintf "; [l%i]" (index+1)
  //             let proof_line : string = ppProofLine line_ending (indent, formula, rule)
  //             sprintf "%s%s" s proof_line
  //           ) preamble (List.indexed box_proof)
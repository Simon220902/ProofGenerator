module BoxProofSyntax

open ProofSyntax
open OccursFreeIn
open Substitute
open ProofChecker

let formula_rule_space = 3
let line_number_space = 3

type Formula_b =
  | Top_b | Bot_b
  | Neg_b of Formula_b
  | Con_b of Formula_b * Formula_b
  | Dis_b of Formula_b * Formula_b
  | Imp_b of Formula_b * Formula_b
  | Pred_b of PredName * (Term list)
  | All_b of VarName * Formula_b
  | Exi_b of VarName * Formula_b
  | Eq_b  of Term * Term
  | Variable_b of VarName
  | Unknown

type LineNr = int
type Interval = int * int
type indent = int

type Rule =
  // Intuitionistic Propositional Rules
  | Premise_b
  | Assumption_b
  | Variable_intro
  | ConE1_b of LineNr
  | ConE2_b of LineNr
  | ConI_b  of LineNr * LineNr
  | DisE_b  of LineNr * Interval * Interval
  | DisI1_b of LineNr
  | DisI2_b of LineNr
  | ImpE_b  of LineNr * LineNr
  | ImpI_b  of Interval
  | NegE_b  of LineNr * LineNr
  | NegI_b  of Interval
  | BotE_b  of LineNr
  // Classic Propositional Rules
  | PBC_b of Interval
  // Intuitionistic First-Order Rules
  | ExiE_b  of LineNr * Interval     // Gamma |- Exi x. P ; (x' ; Gamma,P[x'/x] |- Q)  ==>  Q
  | ExiI_b  of LineNr        // Gamma |- P[x'/x] ; x' ; x                      ==>  Exi x.P
  | AllE_b  of LineNr                   // Gamma |- All x. P ; t                          ==>  P[t/x]
  | AllI_b  of Interval    // (x' ; Gamma |- P[x'/x]) ; x                    ==>  All x. P
  | EqI_b                         // t                                              ==>  t = t
  | EqE_b   of LineNr * LineNr        // Gamma |- t1 = t2 ; Gamma |- P[t1/x] ; P[t2/x]  ==>  P[t2/x]

type BoxProof = (indent * Formula_b * Rule) list

let precedence_b = function
  | Top_b | Bot_b | Pred_b _ -> 6
  | Eq_b _ -> 5
  | Neg_b _ -> 4
  | Con_b _ -> 3
  | Dis_b _ -> 2
  | Imp_b _ -> 1
  | All_b _ | Exi_b _ -> 0
  | _ -> 7

let associativity = function
  | Top_b | Bot_b | Pred_b _ -> NonAssociative
  | Neg_b _ -> NonAssociative 
  | Eq_b _ -> RightAssociative
  | Con_b _ -> LeftAssociative
  | Dis_b _ -> LeftAssociative
  | Imp_b _ -> RightAssociative
  | All_b _ | Exi_b _ -> RightAssociative 
  | _ -> NonAssociative

let ppFormula_b f =
  let rec ppFormulaHelper f i =
    let ppF = addNecessaryParen (i+1) f
    match f with
    | Top_b -> "⊤"
    | Bot_b -> "⊥"
    | Neg_b f' -> sprintf "¬%s" (ppF f' Right)
    | Con_b (f1, f2) -> sprintf "%s ∧ %s" (ppF f1 Left) (ppF f2 Right)
    | Dis_b (f1, f2) -> sprintf "%s ∨ %s" (ppF f1 Left) (ppF f2 Right)
    | Imp_b (f1, f2) -> sprintf "%s → %s" (ppF f1 Left) (ppF f2 Right)
    | Pred_b (pn, terms) ->
      if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
      else pn
    | All_b (x, f) -> sprintf "∀%s. %s" x (ppF f Right)
    | Exi_b (x, f) -> sprintf "∃%s. %s" x (ppF f Right)
    | Eq_b  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)
    | Variable_b var_name -> var_name
    | Unknown -> "???"

  and addNecessaryParen i outer_f inner_f pos= 
    let outer_p = precedence_b outer_f
    let inner_p = precedence_b inner_f
    let str = ppFormulaHelper inner_f i
    match inner_f with
    | All_b _ | Exi_b _ -> 
      if pos = Right && i = 1 then str
      else "(" + str + ")"
    | _ -> 
      if inner_p < outer_p then "(" + str + ")" 
      elif inner_p = outer_p && associativity inner_f = RightAssociative && pos = Left then "(" + str + ")"
      elif inner_p = outer_p && associativity inner_f = LeftAssociative && pos = Right then "(" + str + ")"
      else str
  
  ppFormulaHelper f 0

let ppInterval (line_nr1, line_nr2) = sprintf "%d-%d" line_nr1 line_nr2

let ppRule rule =
  match rule with
  | Premise_b ->                            "premise"
  | Assumption_b ->                         "assumption"
  | Variable_intro ->                       "variable"
  | ConE1_b line_nr ->              sprintf "∧e₁ %d" line_nr
  | ConE2_b line_nr ->              sprintf "∧e₂ %d" line_nr
  | ConI_b  (line_nr1, line_nr2) -> sprintf "∧i %d %d" line_nr1 line_nr2
  | DisE_b  (l1, i1, i2) ->         sprintf "∨e %d %s %s" l1 (ppInterval i1) (ppInterval i2)
  | DisI1_b line_nr ->              sprintf "∨i₁ %d" line_nr
  | DisI2_b line_nr ->              sprintf "∨i₂ %d" line_nr
  | ImpE_b  (line_nr1, line_nr2) -> sprintf "→e %d %d" line_nr1 line_nr2
  | ImpI_b  interval ->             sprintf "→i %s" (ppInterval interval)
  | NegE_b  (line_nr1, line_nr2) -> sprintf "¬e %d %d" line_nr1 line_nr2
  | NegI_b  interval ->             sprintf "¬i %s" (ppInterval interval)
  | BotE_b  line_nr ->              sprintf "⊥e %d" line_nr
  | PBC_b interval ->               sprintf "PBC %s" (ppInterval interval)
  | ExiE_b (line_nr, interval) ->   sprintf "∃e %d %s" line_nr (ppInterval interval)
  | ExiI_b line_nr ->               sprintf "∃i %d" line_nr
  | AllE_b line_nr ->               sprintf "∀e %d" line_nr  
  | AllI_b interval ->              sprintf "∀i %s" (ppInterval interval)
  | EqI_b ->                                "=i"                        
  | EqE_b (line_nr1, line_nr2  ) -> sprintf "=e %d %d" line_nr1 line_nr2

let findBoxLines box_proof =
  let indexed = List.mapi (fun i elm -> (i, elm)) box_proof
  
  let rec findTopLines indexed lines = 
    match indexed with
    | [] -> lines
    | (i, (_, _, Assumption_b))   :: rst 
    | (i, (_, _, Variable_intro)) :: ((_,(_, _, Assumption_b))::rst) 
    | (i, (_, _, Variable_intro)) :: rst -> 
      findTopLines rst (i::lines)
    | _::rst -> findTopLines rst lines
  
  let rec findBottomLines indexed lines = 
    match indexed with
    | [] -> lines
    | (i1,(indent1, _, _))::((_,(indent2, _, Variable_intro))::((_,(_, _, Assumption_b))::rst)) 
      when indent1 = indent2 -> 
        findBottomLines rst (i1::lines)
    | (i1,(indent1, _, r1))::((_,(indent2, _, Assumption_b))::rst) 
      when indent1 = indent2 && not (r1 = Variable_intro) -> 
        findBottomLines rst (i1::lines)
    | (i1,(indent1, _, _))::((_,(indent2, _, _))::rst) when indent1 = indent2 + 1 -> 
      findBottomLines (indexed.Tail) (i1::lines)
    | _::rst -> findBottomLines rst lines
  
  let toplines = findTopLines indexed [] |> List.rev
  let bottomlines = findBottomLines indexed [] |> List.rev
  (toplines, bottomlines)

let makeTopLine longest_formula longest_rule indent connect =
  let verticle_lines = String.replicate (indent - 1) "│"
  let horizontal_lines = String.replicate (longest_rule+longest_formula+formula_rule_space-2*indent) "─"
  sprintf "│%-*s%s┌%s┐%s│\n" line_number_space "┆" verticle_lines horizontal_lines verticle_lines

let makeBottomLine longest_formula longest_rule indent connect =
  let verticle_lines = String.replicate (indent - 1) "│"
  let horizontal_lines = String.replicate (longest_rule+longest_formula+formula_rule_space-2*indent) "─"
  sprintf "\n│%-*s%s└%s┘%s│" line_number_space "┆" verticle_lines horizontal_lines verticle_lines

let ppBoxProofLine longest_formula longest_rule (toplines, bottomlines) line_nr (indent, f, rule) =
  let bottomline_above = List.exists (fun e -> e = line_nr - 1) bottomlines
  let topline_below    = List.exists (fun e -> e = line_nr + 1) toplines
  let topline    = 
    if List.exists (fun e -> e = line_nr) toplines 
    then makeTopLine longest_formula longest_rule indent bottomline_above 
    else ""
  let bottomline = 
    if List.exists (fun e -> e = line_nr) bottomlines 
    then makeBottomLine longest_formula longest_rule indent topline_below
    else ""
  let verticle_lines = String.replicate indent "│"
  let boxed_formula = verticle_lines + " " + ppFormula_b f
  let rule = ppRule rule
  sprintf "%s│%-*d%-*s%-*s%s│%s" topline line_number_space (line_nr + 1) (longest_formula+formula_rule_space) boxed_formula (longest_rule - indent) rule verticle_lines bottomline

let ppBoxProof (box_proof : BoxProof) =
  let longest_formula = 
    List.map (fun (indent, f, _) -> (ppFormula_b f |> String.length) + indent) box_proof
    |> List.max
  let longest_rule = 
    List.map (fun (indent, _, r) -> (ppRule r |> String.length) + indent) box_proof
    |> List.max
  let box_proof_strings = List.mapi (ppBoxProofLine longest_formula longest_rule (findBoxLines box_proof)) box_proof
  let box_width = line_number_space + longest_formula + formula_rule_space + longest_rule
  let horizontal_lines = (String.replicate box_width "─")
  let topline = sprintf "┌%s┐\n" horizontal_lines
  let prooflines = String.concat "\n" box_proof_strings
  let bottomline = sprintf "\n└%s┘\n" horizontal_lines
  topline + prooflines + bottomline

let rec convert formula =
  match formula with
  | Top -> Top_b
  | Bot -> Bot_b
  | Neg f -> Neg_b (convert f)
  | Con (f1, f2) -> Con_b (convert f1, convert f2)
  | Dis (f1, f2) -> Dis_b (convert f1, convert f2)
  | Imp (f1, f2) -> Imp_b (convert f1, convert f2)
  | Pred (pred_name, terms) -> Pred_b (pred_name, terms)
  | All (var_name, f) -> All_b (var_name, convert f)
  | Exi (var_name, f) -> Exi_b (var_name, convert f)
  | Eq (t1, t2) -> Eq_b (t1, t2)

exception ConversionError

let convertToTree formula =
  let rec cTTH f =
    match f with
    | Top_b -> Top
    | Bot_b -> Bot
    | Neg_b f -> Neg (cTTH f)
    | Con_b (f1, f2) -> Con (cTTH f1, cTTH f2)
    | Dis_b (f1, f2) -> Dis (cTTH f1, cTTH f2)
    | Imp_b (f1, f2) -> Imp (cTTH f1, cTTH f2)
    | Pred_b (pred_name, terms) -> Pred (pred_name, terms)
    | All_b (var_name, f) -> All (var_name, cTTH f)
    | Exi_b (var_name, f) -> Exi (var_name, cTTH f)
    | Eq_b (t1, t2) -> Eq (t1, t2)
    | _ -> raise ConversionError
  try 
    Some (cTTH formula)
  with
    | ConversionError -> None

let makeBoxProof ((_, antecedents, succedent, proof) : ProofSchema) : BoxProof =
  let premises = List.map (fun (name, antecedent) -> (0, convert antecedent, Premise_b)) (Map.toList antecedents)
  let assumption_map = Map.ofList (List.mapi (fun i (name, antecedent) -> (name, (i+1, convert antecedent))) (Map.toList antecedents)) 
  let len = List.length
  let rec ProofToBoxProof indent current_proof_len assumption_map proof =
    let PTBP = ProofToBoxProof indent current_proof_len assumption_map
    match proof with
    | Assumption assump_name -> 
      match Map.tryFind assump_name assumption_map with 
      | Some (line_nr, formula) -> ([], formula, line_nr)
      | None -> ([], Unknown, -1)

    | ConE1 proof ->
      let (added_proof, f, line_nr) = PTBP proof
      let ret_formula = match f with 
                        | Con_b (f1, _) -> f1
                        | _ -> Unknown
      let all_added = added_proof@[(indent, ret_formula, ConE1_b line_nr)]
      let total_proof_len = current_proof_len + List.length all_added
      (all_added, ret_formula, total_proof_len)
     
    | ConE2 proof ->
      let (added_proof, f, line_nr) = PTBP proof
      let ret_formula = match f with 
                        | Con_b (_, f2) -> f2
                        | _ -> Unknown
      let all_added = added_proof@[(indent, ret_formula, ConE2_b line_nr)]
      let total_proof_len = current_proof_len + List.length all_added
      (all_added, ret_formula, total_proof_len)

    | ConI (proof1, proof2) -> 
      let (added_proof1, f1, line_nr1) = PTBP proof1
      let (added_proof2, f2, line_nr2) = ProofToBoxProof indent (current_proof_len + len added_proof1) assumption_map proof2
      let ret_formula = Con_b (f1, f2)
      let all_added = added_proof1@added_proof2@[(indent, ret_formula, ConI_b (line_nr1, line_nr2))]
      let total_proof_len = current_proof_len + len all_added
      (all_added,  ret_formula, total_proof_len)

    | DisE (dis_proof, (assump_name1, proof1), (assump_name2, proof2)) ->
      let (added_proof, f, line_nr1) = PTBP dis_proof
      let current_proof_len' = current_proof_len + len added_proof

      let (f1, f2) = match f with
                     | Dis_b (f1, f2) -> (f1, f2)
                     | _ -> (Unknown, Unknown)

      let line_nr2 = current_proof_len' + 1
      let assumption_map1 = Map.add (assump_name1) (line_nr2, f1) assumption_map  
      let assumption_box1 = [indent + 1, f1, Assumption_b]
      let (added_proof1, f_res1, line_nr3) = ProofToBoxProof (indent+1) line_nr2 assumption_map1 proof1
      
      let line_nr4 = line_nr2 + len added_proof1 + 1
      let assumption_map2 = Map.add (assump_name2) (line_nr4, f2) assumption_map
      let assumption_box2 = [indent + 1, f2, Assumption_b]
      let (added_proof2, ret_formula, line_nr5) = ProofToBoxProof (indent + 1) line_nr4 assumption_map2 proof2

      let all_added = added_proof @ assumption_box1 @ added_proof1 @ assumption_box2 @ added_proof2 @ [indent, ret_formula, DisE_b (line_nr1, (line_nr2, line_nr3), (line_nr4, line_nr5))]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
     
    | DisI1 (proof, f2) -> 
      let (added_proof, f1, line_nr) = PTBP proof
      let ret_formula = Dis_b (f1, convert f2)
      let all_added = added_proof@[indent, ret_formula, DisI1_b line_nr]
      let total_proof_len = current_proof_len + List.length all_added
      (all_added, ret_formula, total_proof_len)
    | DisI2 (f1, proof) -> 
      let (added_proof, f2, line_nr) = PTBP proof
      let ret_formula = Dis_b (convert f1, f2)
      let all_added = added_proof@[indent, ret_formula, DisI2_b line_nr]
      let total_proof_len = current_proof_len + List.length all_added
      (all_added, ret_formula, total_proof_len)

    | ImpE (proof1, proof2) ->
      let (added_proof1, f1, line_nr1) = PTBP proof1
      let current_proof_len' = current_proof_len + len added_proof1
      let (added_proof2, f2, line_nr2) = ProofToBoxProof indent current_proof_len' assumption_map proof2
      let ret_formula = match f1 with
                        | Imp_b (f1L, f1R) -> f1R
                        | _ -> Unknown
      let all_added = added_proof1@added_proof2@[indent, ret_formula, ImpE_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
      
    | ImpI ((assump_name, assump_f), proof) ->
      let line_nr1 = current_proof_len + 1
      let assumption_map' = Map.add assump_name (line_nr1,  convert assump_f) assumption_map
      let assumption_box = [indent + 1, convert assump_f, Assumption_b]

      let (added_proof, f, line_nr2) = ProofToBoxProof (indent + 1) line_nr1 assumption_map' proof
      let ret_formula = Imp_b (convert assump_f, f)
      let all_added = assumption_box@added_proof@[indent, ret_formula, ImpI_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + List.length all_added
      (all_added, ret_formula, total_proof_len)

    | NegE (proof1, proof2) ->
      let (added_proof1, f1, line_nr1) = PTBP proof1
      let current_proof_len' = current_proof_len + len added_proof1
      let (added_proof2, f2, line_nr2) = ProofToBoxProof indent current_proof_len' assumption_map proof2
      let ret_formula = Bot_b
      let all_added = added_proof1@added_proof2@[indent, Bot_b, NegE_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
    
    | NegI ((assump_name, assump_f), proof) ->
      let line_nr1 = current_proof_len + 1
      let assumption_map' = Map.add assump_name (line_nr1, convert assump_f) assumption_map
      let assumption_box = [indent + 1, convert assump_f, Assumption_b]
      let (added_proof, f, line_nr2) = ProofToBoxProof (indent + 1) line_nr1 assumption_map' proof
      let ret_formula = Neg_b (convert assump_f)
      let all_added = assumption_box@added_proof@[indent,  ret_formula, NegI_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
   
    | BotE  (bot_proof, f) ->
      let (added_proof, _, line_nr) = PTBP bot_proof
      let ret_formula = convert f
      let all_added = added_proof@[indent, ret_formula, BotE_b line_nr]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
    
    // Classic Propositional Rules
    | PBC ((assump_name, assump_f), proof) ->
      let line_nr1 = current_proof_len + 1
      let assumption_map' = Map.add assump_name (line_nr1, convert assump_f) assumption_map
      let assumption_box = [indent + 1, convert assump_f, Assumption_b]
      let (added_proof, _, line_nr2) = ProofToBoxProof (indent + 1) line_nr1 assumption_map' proof

      let ret_formula = match assump_f with
                        | Neg f -> convert f
                        | _ -> Unknown
      let all_added = assumption_box@added_proof@[indent, ret_formula, PBC_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)

    // Intuitionistic First-Order Rules
    | ExiE (assump_name, proof1, (x', proof2)) ->
      let (added_proof1, f1, line_nr1) = PTBP proof1
      let assump_f = 
        match convertToTree f1 with
        | Some (Exi (var_name, formula)) ->
          convert (substitute (Var x') var_name formula)
        | _ -> Unknown
      let line_nr2 = current_proof_len + 1
      let line_nr3 = line_nr1 + 1
      let variable_box = [indent + 1, Variable_b x', Variable_intro]
      let assumption_map' = Map.add assump_name (line_nr2, assump_f) assumption_map
      let assumption_box = [indent + 1, assump_f, Assumption_b]
      let (added_proof, ret_formula, line_nr4) = ProofToBoxProof (indent + 1) line_nr3 assumption_map' proof2
      let all_added = variable_box@assumption_box@added_proof@[indent, ret_formula, ExiE_b (line_nr1, (line_nr2, line_nr4))]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)

    | ExiI (f', proof, term, x') -> 
      let (added_proof, f, line_nr) = PTBP proof
      let ret_formula = Exi_b (x', convert f')
      let all_added = added_proof@[indent, ret_formula, ExiI_b (line_nr)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)

    | AllE  (proof, term) ->
      let (added_proof, f, line_nr) = PTBP proof
      let ret_formula = match convertToTree f with
                        | Some (All (x, f)) -> substitute term x f |> convert
                        | _ -> Unknown
      let all_added = added_proof@[indent, ret_formula, AllE_b (line_nr)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
     
    | AllI ((x', proof), x) ->
      let line_nr1 = current_proof_len + 1
      let (added_proof, f, line_nr2) = PTBP proof
      let ret_formula = match convertToTree f with
                        | Some f' -> All_b (x, substitute (Var x) x' f' |> convert)
                        | None -> All_b (x, Unknown)
      let all_added = added_proof@[indent, ret_formula, AllI_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
    
    | EqI t -> ([indent, Eq_b (t, t), EqI_b], Eq_b (t, t), current_proof_len + 1)

    | EqE ((f', x), proof1, proof2) ->
      let (added_proof1, f1, line_nr1) = PTBP proof1
      let current_proof_len' = current_proof_len + len added_proof1
      let (added_proof2, f2, line_nr2) = ProofToBoxProof indent current_proof_len' assumption_map proof2
      let ret_formula = match f1 with
                        | Eq_b (t1, t2) -> substitute t2 x f' |> convert
                        | _ -> Unknown
      let all_added = added_proof1@added_proof2@[indent, ret_formula, EqE_b (line_nr1, line_nr2)]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
     
  let (the_proof, _, _) = ProofToBoxProof 0 (len premises) assumption_map proof
  premises@the_proof


// let replacementFormula eq f f' : VarName*Formula_b =
//   let (t1, t2) = match eq with Eq_b (t1, t2) -> (t1, t2) | failwithf "Argument eq in replacementFormula needs to be an equal formula but was %s" (ppFormula_b eq)
//   let rec getAllVariables formula =
//     let rec getAllVariablesTerm term =
//       match term with
//       | Var v -> Set.singleton v
//       | Fun (_, terms) -> Set.unionMany (List.map getAllVariablesTerm terms)
//     match formula with
//     | Top | Bot -> Set.empty
//     | Neg f -> getAllVariables f
//     | Con (f1, f2) 
//     | Dis (f1, f2) 
//     | Imp (f1, f2) -> Set.union (getAllVariables f1) (getAllVariables f2)
//     | All (x, f) | Exi (x, f) -> Set.remove x (getAllVariables f)
//     | Pred (_, terms) -> Set.unionMany (List.map getAllVariablesTerm terms)
//     | Eq  (term1, term2) -> Set.union (getAllVariablesTerm term1) (getAllVariablesTerm term2)
//   let free_variable =
//     let used_variables = 

let rec ppBoxProverFormula  (formula : Formula_b) : string =
  let pp = ppBoxProverFormula
  let rec ppTerms = function
    | Var vn -> vn
    | Fun (fn, terms) -> sprintf "(%s %s)" fn (String.concat " " (List.map ppTerms terms))
  match formula with
  | Top_b -> "top"
  | Bot_b -> "bot"
  | Neg_b f -> sprintf "~%s" (pp f)
  | Con_b (f1, f2) -> sprintf "(%s /\\ %s)" (pp f1) (pp f2)
  | Dis_b (f1, f2) -> sprintf "(%s \\/ %s)" (pp f1) (pp f2)
  | Imp_b (f1, f2) -> sprintf "(%s => %s)" (pp f1) (pp f2)
  | Pred_b (pn, terms) -> sprintf "(%s %s)" pn (String.concat " " (List.map ppTerms terms))
  | All_b (v, f) -> sprintf "(all ([%s] %s))" v (pp f)
  | Exi_b (v, f) -> sprintf "(exi ([%s] %s))" v (pp f)
  | Eq_b  (t1, t2) -> sprintf "%s == %s" (ppTerm t1) (ppTerm t2)
  | Variable_b v -> sprintf "var[%s]" v
  | Unknown -> "_"

// let ppBoxProver (box_proof : BoxProof) =
//   let ppIndent i = String.replicate i "  "
//   let ppInterval lnr1 lnr2 = sprintf "l%s_to_l%s" lnr1 lnr2
//   let rindent = ppIndent 3
//   let ppF = ppBoxProverFormula
//   let ppProofLine line_ending ((i, f, r) : (indent * Formula_b * Rule)) =
//     let lindent = ppIndent i
//     //  top               by top_i ; [l0]
//     match r with
//     | Premise_b -> sprintf "%s%s%sby premise%s" lindent (ppF f) rindent line_ending  //left_indent formula right_indent rule line_number
//     | Assumption_b -> sprintf "%s%s%sby assumption%s" lindent (ppF f) rindent line_ending
//     | Variable_intro -> sprintf "%s%s" lindent (ppF f)
//     | ConE1_b lnr -> sprintf "%s%s%sby con_e1 l%s %s" lindent (ppF f) rindent lnr line_ending
//     | ConE2_b lnr -> sprintf "%s%s%sby con_e2 l%s %s" lindent (ppF f) rindent lnr line_ending
//     | ConI_b  (lnr1, lnr2) -> sprintf "%s%s%sby con_i l%s l%s %s" lindent (ppF f) rindent lnr line_ending
//     | DisE_b  (lnr, box1, box2) -> sprintf "%s%s%sby dis_e l%s %s %s %s" lindent (ppF f) rindent lnr (ppInterval box1) (ppInterval box2) line_ending
//     | DisI1_b lnr -> sprintf "%s%s%sby dis_i1 l%s %s" lindent (ppF f) rindent lnr line_ending
//     | DisI2_b lnr -> sprintf "%s%s%sby dis_i2 l%s %s" lindent (ppF f) rindent lnr line_ending
//     | ImpE_b  (lnr1, lnr2) -> sprintf "%s%s%sby imp_e l%s l%s %s" lindent (ppF f) rindent lnr1 lnr2 line_ending
//     | ImpI_b  box -> sprintf "%s%s%sby imp_i %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
//     | NegE_b  (lnr1, lnr2) -> sprintf "%s%s%sby neg_e l%s l%s %s" lindent (ppF f) rindent lnr line_ending
//     | NegI_b  box -> sprintf "%s%s%sby neg_i %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
//     | BotE_b  lnr -> sprintf "%s%s%sby bot_e l%s %s" lindent (ppF f) rindent lnr line_ending
//     // // Classic Propositional Rules
//     | PBC_b box -> sprintf "%s%s%sby pbc %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
//     // // Intuitionistic First-Order Rules
//     | ExiE_b (lnr, box) -> sprintf "%s%s%sby exi_e l%s %s %s" lindent (ppF f) rindent lnr (ppInterval box) line_ending
//     | ExiI_b lnr -> sprintf "%s%s%sby exi_i l%s %s" lindent (ppF f) rindent lnr line_ending
//     | AllE_b lnr -> sprintf "%s%s%sby all_e l%s %s" lindent (ppF f) rindent lnr line_ending
//     | AllI_b box -> sprintf "%s%s%sby all_i %s %s" lindent (ppF f) rindent (ppInterval box) line_ending
//     | EqI_b -> sprintf "%s%s%sby eq_i %s" lindent (ppF f) rindent line_ending
//     (*
//     Okay here we need to determine which was actually replaced and then f
//       lnr1: t1 = t2
//       lnr2: P(t1, t2, t3, t1)
//       Formula on this line: P(t2, t2, t3, t1)
//       ==> ([t1'] P(t1', t2, t3, t1))

//       How can we do this:
//       - First determine what t1 and t2 is.
//       - Then find a variable that is free in: t1, t2, lnr2 and the formula on this line
//       - Then parallel recurse on both lnr2 and the formula on this line and each time t1 has been replaced with t2, then insert the new free variable.

//     *)
//     // | EqE_b   of LineNr * LineNr        // Gamma |- t1 = t2 ; Gamma |- P[t1/x] ; P[t2/x]  ==>  P[t2/x]
//     | _ -> failwith "rest not implemented yet"

//   List.mapi ppProofLine box_proof
//   |> String.concat "\n"
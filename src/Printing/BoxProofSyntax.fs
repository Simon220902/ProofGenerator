module BoxProofSyntax

open ProofSyntax
open OccursFreeIn
open Substitute
open ProofChecker

let formula_rule_space = 3
let line_number_space = 1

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
  | TopI_b
  | Copy of LineNr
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
  | Cut_b of LineNr * Interval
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
  | TopI_b ->                               "⊤i"
  | Copy line_nr ->                 sprintf "copy %d" line_nr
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
  | Cut_b (line_nr, interval) ->    sprintf "cut %d %s" line_nr (ppInterval interval)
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
    | (i, (indent1, _, Variable_intro)) :: ((_,(indent2, _, Assumption_b))::rst) when indent1 = indent2 ->
      findTopLines rst (i::lines)
    | (i, (_, _, Assumption_b))   :: rst 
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

let makeTopLine longest_line_nr longest_formula longest_rule indent connect =
  let verticle_lines = String.replicate (indent - 1) "│"
  let horizontal_lines = String.replicate (longest_rule+longest_formula+formula_rule_space-2*indent) "─"
  sprintf "│%-*s%s┌%s┐%s│\n" (longest_line_nr + line_number_space) "┆" verticle_lines horizontal_lines verticle_lines

let makeBottomLine longest_line_nr longest_formula longest_rule indent connect =
  let verticle_lines = String.replicate (indent - 1) "│"
  let horizontal_lines = String.replicate (longest_rule+longest_formula+formula_rule_space-2*indent) "─"
  sprintf "\n│%-*s%s└%s┘%s│" (longest_line_nr + line_number_space) "┆" verticle_lines horizontal_lines verticle_lines

let ppBoxProofLine longest_line_nr longest_formula longest_rule (toplines, bottomlines) line_nr (indent, f, rule) =
  let bottomline_above = List.exists (fun e -> e = line_nr - 1) bottomlines
  let topline_below    = List.exists (fun e -> e = line_nr + 1) toplines
  let topline    = 
    if List.exists (fun e -> e = line_nr) toplines 
    then makeTopLine longest_line_nr longest_formula longest_rule indent bottomline_above 
    else ""
  let bottomline = 
    if List.exists (fun e -> e = line_nr) bottomlines 
    then makeBottomLine longest_line_nr longest_formula longest_rule indent topline_below
    else ""
  let verticle_lines = String.replicate indent "│"
  let boxed_formula = verticle_lines + " " + ppFormula_b f
  let rule = ppRule rule
  sprintf "%s│%-*d%-*s%-*s%s│%s" topline (longest_line_nr + line_number_space) (line_nr + 1) (longest_formula+formula_rule_space) boxed_formula (longest_rule - indent) rule verticle_lines bottomline

let ppBoxProof (box_proof : BoxProof) =
  let longest_formula = 
    List.map (fun (indent, f, _) -> (ppFormula_b f |> String.length) + indent) box_proof
    |> List.max
  let longest_rule = 
    List.map (fun (indent, _, r) -> (ppRule r |> String.length) + indent) box_proof
    |> List.max
  let longest_line_nr = (sprintf "%d" (box_proof.Length)).Length
  let box_proof_strings = List.mapi (ppBoxProofLine longest_line_nr longest_formula longest_rule (findBoxLines box_proof)) box_proof
  let box_width = longest_line_nr + line_number_space + longest_formula + formula_rule_space + longest_rule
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

let makeBoxProof ((_, _, antecedents, succedent, proof) : ProofSchema) : BoxProof =
  let premises = List.map (fun (name, antecedent) -> (0, convert antecedent, Premise_b)) (Map.toList antecedents)
  let assumption_map = Map.ofList (List.mapi (fun i (name, antecedent) -> (name, (i+1, convert antecedent))) (Map.toList antecedents)) 
  let len = List.length
  let rec ProofToBoxProof indent current_proof_len assumption_map proof =
    let PTBP = ProofToBoxProof indent current_proof_len assumption_map
    let openBox indent current_proof_len assumption_map proof = // ProofToBoxProof indent current_proof_len assumption_map proof
      let (added_proof, ret_formula, line_nr) = ProofToBoxProof indent current_proof_len assumption_map proof
      match proof with
      | Assumption assump_name ->
        match Map.tryFind assump_name assumption_map with 
        | Some (line_nr, _) -> (added_proof@[indent, ret_formula, Copy line_nr], ret_formula, current_proof_len + 1)
        | None -> (added_proof@[indent, ret_formula, Copy -1], ret_formula, current_proof_len + 1)
      | _ -> (added_proof, ret_formula, line_nr)
    match proof with
    | Assumption assump_name -> 
      match Map.tryFind assump_name assumption_map with 
      | Some (line_nr, formula) -> ([], formula, line_nr)
      | None -> ([], Unknown, -1)
    | TopI ->
      let ret_formula = Top_b
      let all_added = [(indent, ret_formula, TopI_b)]
      let total_proof_len = current_proof_len + List.length all_added
      (all_added, ret_formula, total_proof_len)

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
      let (added_proof1, f_res1, line_nr3) = openBox (indent+1) line_nr2 assumption_map1 proof1
        // ProofToBoxProof (indent+1) line_nr2 assumption_map1 proof1
      
      let line_nr4 = line_nr2 + len added_proof1 + 1
      let assumption_map2 = Map.add (assump_name2) (line_nr4, f2) assumption_map
      let assumption_box2 = [indent + 1, f2, Assumption_b]
      let (added_proof2, ret_formula, line_nr5) = openBox (indent + 1) line_nr4 assumption_map2 proof2
        // ProofToBoxProof (indent + 1) line_nr4 assumption_map2 proof2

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

      let (added_proof, f, line_nr2) = openBox (indent + 1) line_nr1 assumption_map' proof
        // ProofToBoxProof (indent + 1) line_nr1 assumption_map' proof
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
      let (added_proof, f, line_nr2) = openBox (indent + 1) line_nr1 assumption_map' proof
        // ProofToBoxProof (indent + 1) line_nr1 assumption_map' proof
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
    | Cut (proof1, (assump_name, assump_f, proof2)) ->
      let (added_proof1, f1, line_nr1) = PTBP proof1
      let current_proof_len' = current_proof_len + len added_proof1
      let line_nr2 = current_proof_len' + 1
      let assumption_map' = Map.add assump_name (line_nr2,  convert assump_f) assumption_map
      let assumption_box = [indent + 1, convert assump_f, Assumption_b]
      let (added_proof2, f2, line_nr3) = openBox (indent + 1) line_nr2 assumption_map' proof2
      let ret_formula = f2
      let all_added = added_proof1@assumption_box@added_proof2@[indent, ret_formula, Cut_b (line_nr1, (line_nr2, line_nr3))]
      let total_proof_len = current_proof_len + len all_added
      (all_added, ret_formula, total_proof_len)
    // Classic Propositional Rules
    | PBC ((assump_name, assump_f), proof) ->
      let line_nr1 = current_proof_len + 1
      let assumption_map' = Map.add assump_name (line_nr1, convert assump_f) assumption_map
      let assumption_box = [indent + 1, convert assump_f, Assumption_b]
      let (added_proof, _, line_nr2) = openBox (indent + 1) line_nr1 assumption_map' proof
        // ProofToBoxProof (indent + 1) line_nr1 assumption_map' proof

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
      let line_nr2 = line_nr1 + 1 
      let line_nr3 = line_nr2 + 1
      let variable_box = [indent + 1, Variable_b x', Variable_intro]
      let assumption_map' = Map.add assump_name (line_nr3, assump_f) assumption_map
      let assumption_box = [indent + 1, assump_f, Assumption_b]
      let (added_proof, ret_formula, line_nr4) = openBox (indent + 1) line_nr3 assumption_map' proof2
        // ProofToBoxProof (indent + 1) line_nr3 assumption_map' proof2
      let all_added = added_proof1@variable_box@assumption_box@added_proof@[indent, ret_formula, ExiE_b (line_nr1, (line_nr2, line_nr4))]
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
      let variable_box = [indent + 1, Variable_b x', Variable_intro]
      let (added_proof, f, line_nr2) = openBox (indent + 1) line_nr1 assumption_map proof
        // PTBP proof
      let ret_formula = match convertToTree f with
                        | Some f' -> All_b (x, substitute (Var x) x' f' |> convert)
                        | None -> All_b (x, Unknown)
      let all_added = variable_box@added_proof@[indent, ret_formula, AllI_b (line_nr1, line_nr2)]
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
    | None -> findTermOfVarSubstitution var var_f1 term_f1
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
  | _ -> failwith "Formulas did not match in findTermOfVarSubstitution"



let ppBoxProver proof_name (proof_schema : ProofSchema) =
  let (pred_fun_arities, parameters, antecedents, succedent, proof) = proof_schema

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
        | None -> failwithf "Could not find replacement term for l%i" lnr
      sprintf "%s%s%sby exi_i %s l%i %s" lindent (ppF f) rindent (ppTerm replacement_term) lnr line_ending
    | AllE_b lnr ->
      let (var, var_formula) =
        match box_proof[lnr-1] with
        | (_, All_b (v, f), _) -> (v, f)
        | (_, f, _) -> failwithf "Formula %s for AllE was not universal quantifier" (ppF f)
      let replacement_term =
        match findTermOfVarSubstitution var var_formula f with
        | Some t -> t
        | None -> failwithf "Could not find replacement term for l%i" lnr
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
  let all_variables =
    (Set.unionMany (List.map getAllVariables antecedents_b))
    |> Set.union (getAllVariables succedent_b)
  let term_arity arity = String.replicate arity "term -> "
  let pred_to_boxprover pn arity =
    sprintf "{%s : %sprop}" pn (term_arity arity)
  let fun_to_boxprover fn arity =
    sprintf "{%s : %sterm}" fn (term_arity arity)
  let vars_curly_brackets = String.concat "" (Set.map (sprintf "{%s}") all_variables)
  let vars_square_brackets = String.concat "" (Set.map (sprintf "[%s]") all_variables)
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
  
  List.fold folder preamble (List.indexed box_proof)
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
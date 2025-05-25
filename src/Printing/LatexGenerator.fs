module LatexGenerator

open ProofSyntax
open BoxProofSyntax

let precedence_b = function
    | Variable_b _ -> 7
    | Top_b | Bot_b | Unknown | Pred_b _ -> 6
    | Eq_b _ -> 5
    | Neg_b _ -> 4
    | Con_b _ -> 3
    | Dis_b _ -> 2
    | Imp_b _ -> 1
    | All_b _ | Exi_b _ -> 0

let associativity_b = function
  | Variable_b _ | Top_b | Bot_b | Unknown | Pred_b _ -> NonAssociative
  | Neg_b _ -> NonAssociative 
  | Eq_b _ -> RightAssociative
  | Con_b _ -> LeftAssociative
  | Dis_b _ -> LeftAssociative
  | Imp_b _ -> RightAssociative
  | All_b _ | Exi_b _ -> NonAssociative 

let ppFormulab_latex f =
  let rec ppFormulaHelper f right_most =
    let ppF = addNecessaryParen f
    match f with
    | Top_b -> "\\top"
    | Bot_b -> "\\bot"
    | Neg_b (Eq_b  (t1, t2)) -> sprintf "%s \\neg %s" (ppTerm t1) (ppTerm t2)
    | Neg_b f' -> sprintf "\\neg %s" (ppF right_most f' Right)
    | Con_b (f1, f2) -> sprintf "%s \\land %s" (ppF false f1 Left) (ppF right_most f2 Right) //⋀ ∧
    | Dis_b (f1, f2) -> sprintf "%s \\lor %s" (ppF false f1 Left) (ppF right_most f2 Right) //⋁ ∨
    | Imp_b (f1, f2) -> sprintf "%s \\rightarrow %s" (ppF false f1 Left) (ppF right_most f2 Right) 
    | Pred_b (pn, terms) ->
      if terms.Length > 0 then sprintf "%s(%s)" pn (String.concat "," (List.map ppTerm terms))
      else pn
    | All_b (x, f) -> sprintf "\\forall %s. %s" x (ppF right_most f Right)
    | Exi_b (x, f) -> sprintf "\\exists %s. %s" x (ppF right_most f Right)
    | Eq_b  (t1, t2) -> sprintf "%s = %s" (ppTerm t1) (ppTerm t2)
    | Unknown -> "???"
    | Variable_b var_name -> var_name

  and addNecessaryParen outer_f right_most inner_f pos= 
    let outer_p = precedence_b outer_f
    let inner_p = precedence_b inner_f
    let str = ppFormulaHelper inner_f right_most
    match inner_f with
      | All_b _ | Exi_b _ when right_most -> str
      | _ -> 
        if inner_p < outer_p then "(" + str + ")" 
        elif inner_p = outer_p && associativity inner_f = RightAssociative && pos = Left then "(" + str + ")"
        elif inner_p = outer_p && associativity inner_f = LeftAssociative && pos = Right then "(" + str + ")"
        else str

  "\\:" + ppFormulaHelper f true

let ruleToLatex rule =
    "\\= " +
        (match rule with
        | Premise_b -> "premise"
        | Assumption_b -> "assumption"
        | TopI_b -> "\\intro \\top"
        | Copy l -> sprintf "copy \\textsc{\\ %d}" l
        | Variable_intro -> "variable"
        | ConE1_b l -> sprintf "\\elim \\land_1 \\textsc{ %d}" l
        | ConE2_b l -> sprintf "\\elim \\land_2 \\textsc{ %d}" l
        | ConI_b  (l1, l2) -> sprintf "\\intro \\land \\textsc{ %d %d}" l1 l2
        | DisE_b  (l, (i11, i12), (i21, i22)) -> sprintf "\\elim \\lor \\textsc{ %d %d-%d %d-%d}" l i11 i12 i21 i22
        | DisI1_b l -> sprintf "\\intro \\lor_1 \\textsc{ %d}" l
        | DisI2_b l -> sprintf "\\intro \\lor_2 \\textsc{ %d}" l
        | ImpE_b  (l1, l2) -> sprintf "\\elim\\to \\textsc{ %d %d}" l1 l2
        | ImpI_b  (i1, i2) -> sprintf "\\intro\\to \\textsc{ %d-%d}" i1 i2
        | NegE_b  (l1, l2) -> sprintf "\\elim\\neg \\textsc{ %d %d}" l1 l2
        | NegI_b  (i1, i2) -> sprintf "\\intro\\neg \\textsc{ %d-%d}" i1 i2
        | BotE_b  l -> sprintf "\\elim\\bot \\textsc{ %d}" l
        | Cut_b  (l, (i1, i2)) -> sprintf "cut \\textsc{ %d %d-%d}" l i1 i2
        | PBC_b (i1, i2) -> sprintf "PBC \\textsc{ %d-%d}" i1 i2
        | ExiE_b  (l, (i1, i2)) -> sprintf "\\elim\\exists \\textsc{ %d %d-%d}" l i1 i2
        | ExiI_b  l -> sprintf "\\intro\\exists \\textsc{ %d}" l 
        | AllE_b  l -> sprintf "\\elim\\forall \\textsc{ %d}" l 
        | AllI_b  (i1, i2) -> sprintf "\\intro\\forall \\textsc{ %d-%d}" i1 i2
        | EqI_b -> "\\intro ="
        | EqE_b   (l1, l2) -> sprintf "\\elim = \\textsc{ %d %d}" l1 l2)
        + "\\\\"

let ppLatexBoxProofLine (toplines, bottomlines) line_nr (indent, f, rule) =
  let is_topline = List.exists (fun e -> e = line_nr) toplines
  let is_botline = List.exists (fun e -> e = line_nr) bottomlines 
  let tabs indent = String.replicate (indent) "  "
  let topline    = 
    if is_topline
    then tabs (indent - 1) + "\\[\n"
    else ""
  let bottomline = 
    if is_botline
    then "\n" + tabs (indent - 1) + "\\]" 
    else "  "
  let boxed_formula = ppFormulab_latex f
  let rule = ruleToLatex rule
  topline + tabs indent + boxed_formula + rule + bottomline
  
let ppLatexBoxProof (box_proof : BoxProof) : string =
    let begin_logic_proof = "\\begin{proofbox}\n"
    let end_logic_proof = "\\end{proofbox}"
    let toplines, bottomlines = findBoxLines box_proof
    let box_proof_strings = List.mapi (ppLatexBoxProofLine (toplines, bottomlines)) box_proof
    begin_logic_proof + String.concat "\n" box_proof_strings + "\n" + end_logic_proof
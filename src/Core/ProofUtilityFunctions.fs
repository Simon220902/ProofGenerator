module ProofUtilityFunctions

open ProofSyntax

let rec replaceNegationWithImplicationBot f =
  let rni = replaceNegationWithImplicationBot
  match f with
  | Top -> Imp (Bot, Bot) // JUST TESTING SOMETHING!!
  | Bot | Pred _ | Eq  _ -> f
  | Neg f' -> Imp(rni f', Bot)
  | Con (f1, f2) -> Con (rni f1, rni f2)
  | Dis (f1, f2) -> Dis (rni f1, rni f2)
  | Imp (f1, f2) -> Imp (rni f1, rni f2)
  | All (v, f) -> All (v, rni f)
  | Exi (v, f) -> Exi (v, rni f)

let rec getAssumptions proof =
  match proof with
  | Assumption assump ->
    Set.singleton assump
  | DisE (p1, (assump1, p2), (assump2, p3)) ->
    Set.unionMany ((Set.ofList [assump1 ; assump2])::(List.map getAssumptions [p1 ; p2 ; p3]))
  | ExiE (assump, p1, (_, p2)) 
  | Cut (p1, (assump, _, p2)) ->
    Set.add assump (Set.union (getAssumptions p1) (getAssumptions p2))
  | ImpI ((assump, _), p)
  | NegI ((assump, _), p)
  | PBC ((assump, _), p) -> Set.add assump (getAssumptions p)
  | ConE1 p
  | ConE2 p
  | DisI1 (p, _)
  | DisI2 (_, p) 
  | BotE  (p, _)
  | ExiI (_, p, _, _)
  | AllE  (p, _)
  | AllI ((_, p), _) -> getAssumptions p
  | ConI (p1, p2)
  | ImpE (p1, p2)
  | NegE (p1, p2)
  | EqE (_, p1, p2) -> Set.union (getAssumptions p1) (getAssumptions p2)
  | TopI -> Set.empty
  | EqI _ -> Set.empty

let rec getProofDepth proof =
  match proof with 
  | TopI
  | EqI _
  | Assumption _ -> 1
  | DisI1 (p, _) 
  | DisI2 (_, p)
  | ImpI  (_, p) 
  | NegI  (_, p) 
  | BotE  (p, _)  
  | PBC   (_, p)
  | ExiI  (_, p, _, _) 
  | AllE  (p, _) 
  | AllI  ((_, p), _)
  | ConE1 p 
  | ConE2 p -> 1 + getProofDepth p
  | ConI  (p1, p2) 
  | ImpE  (p1, p2) 
  | NegE  (p1, p2) 
  | Cut   (p1, (_, _, p2)) 
  | ExiE  (_, p1, (_, p2)) 
  | EqE  (_, p1, p2) ->
    1 + max (getProofDepth p1)  (getProofDepth p2)
  | DisE  (p1, (_, p2), (_, p3)) ->
    1 + max (getProofDepth p1) (max (getProofDepth p2) (getProofDepth p3))

let rec extractVariablesTerm (term : Term) = 
    match term with
    | Var x -> Set.singleton x
    | Fun (fn, terms) -> List.map extractVariablesTerm terms |> Set.unionMany

let rec extractParametersFormula (formula : Formula) : Set<VarName> =  
  match formula with
  | Top | Bot -> Set.empty
  | Neg f' -> extractParametersFormula f'
  | Con (f1, f2)
  | Dis (f1, f2)
  | Imp (f1, f2) -> Set.union (extractParametersFormula f1) (extractParametersFormula f2)
  | Pred (_, terms)-> List.map extractVariablesTerm terms |> Set.unionMany
  | All ((var_name, _), f')
  | Exi ((var_name, _), f') -> Set.remove var_name (extractParametersFormula f')
  | Eq  (t1, t2) -> Set.union (extractVariablesTerm t1) (extractVariablesTerm t2)

let extractParametersProof  (introduced : Set<VarName>) (proof : Proof) : Map<VarName, Sort> =
  let rec extractParametersProof (introduced : Set<VarName>) (proof : Proof) : Set<VarName> =
    let used_variables =
      match proof with
      | TopI -> Set.empty
      | EqI t -> extractVariablesTerm t
      | Assumption a_n -> Set.empty
      | DisI1 (p, f)
      | DisI2 (f, p) 
      | ImpI  ((_, f), p) 
      | NegI  ((_, f), p) 
      | BotE  (p, f)
      | PBC   ((_, f), p) ->
        Set.union (extractParametersProof introduced p) (extractParametersFormula f)
      | ExiI  (f, p, t, v_n) ->
        Set.union (extractParametersProof introduced p) (extractVariablesTerm t)
      | AllE  (p, t) ->
        Set.union (extractVariablesTerm t) (extractParametersProof introduced p)
      | AllI  (((v_n1, sort), p), v_n2) ->
        extractParametersProof (Set.add v_n1 introduced) p 
      | ConE1 p
      | ConE2 p -> extractParametersProof introduced p
      | ConI  (p1, p2) 
      | ImpE  (p1, p2) 
      | NegE  (p1, p2) ->
        Set.union (extractParametersProof introduced p1) (extractParametersProof introduced p2)
      | Cut   (p1, (a_n, f, p2)) ->
        Set.unionMany [extractParametersProof introduced p1; extractParametersProof introduced p2; extractParametersFormula f]
      | ExiE  (f, p1, (v_n, p2)) -> 
        Set.union (extractParametersProof introduced p1) (extractParametersProof (Set.add v_n introduced) p2)
      | EqE  ((v_n, f), p1, p2) ->
        extractParametersProof introduced p1
      | DisE  (p1, (a_n1, p2), (a_n2, p3)) ->
        Set.unionMany [extractParametersProof introduced p1; extractParametersProof introduced p2; extractParametersProof introduced p3]
    Set.difference used_variables introduced
  Set.union introduced (extractParametersProof introduced proof) |> Set.map (fun vn -> vn, "Uni") |> Set.toList |> Map.ofList

let extractParametersFormulas antecedents =
  Map.toList antecedents |> List.map snd |> List.map extractParametersFormula |> Set.unionMany |> Set.map (fun vn -> vn, "Uni") |> Set.toList |> Map.ofList

let rec extractAllVariableNames proof =
    match proof with
    | TopI
    | Assumption _ -> Set.empty
    | ConE1 p1 
    | DisI1 (p1, _) 
    | DisI2 (_, p1)
    | NegI  (_, p1)
    | PBC  (_, p1)
    | ImpI  ((_, _), p1)
    | BotE  (p1, _)
    | ConE2 p1 -> extractAllVariableNames p1
    | ImpE  (p1, p2)
    | NegE  (p1, p2)
        | Cut   (p1, (_,_,p2))
    | ConI  (p1, p2) -> Set.union (extractAllVariableNames p1) (extractAllVariableNames p2)
    | DisE  (p1, (_, p2), (_, p3)) -> Set.unionMany (List.map extractAllVariableNames [p1;p2;p3])
    | ExiE (_, p1, (vn, p2)) -> Set.add vn (Set.union (extractAllVariableNames p1) (extractAllVariableNames p2))
    | ExiI (_, p1, t, vn) -> Set.add vn (Set.union (extractAllVariableNames p1) (extractVariablesTerm t))
    | AllE  (p1, t) ->  Set.union (extractAllVariableNames p1) (extractVariablesTerm t)
    | AllI  (((vn1, _), p1), vn2) -> Set.union (Set.ofList [vn1; vn2]) (extractAllVariableNames p1) 
    | EqI   t -> extractVariablesTerm t         
    | EqE   ((vn, _), p1, p2) -> 
        Set.add vn (Set.union (extractAllVariableNames p1) (extractAllVariableNames p2))

let extractSignature formula : Signature =
  let rec extractFromTerm (signature : Signature) (term : Term) : Signature =
    let allowed_sorts, m = signature
    match term with
    | Var _ -> Set.singleton "Uni", m
    | Fun (fn, terms) ->
      match Map.tryFind fn m with
      | Some (Some sort, sorts) when sorts.Length = terms.Length ->
        List.fold extractFromTerm signature terms
      | Some (Some sort, sorts) -> failwithf "Function symbol %s was already recorded as having arity %i but is also used with arity %i" fn sorts.Length terms.Length
      | Some (None, _) -> failwithf "Function symbol %s was already recorded as a predicate" fn
      | None ->
        List.fold extractFromTerm (allowed_sorts, Map.add fn (Some "Uni", List.init terms.Length (fun _ -> "Uni")) m) terms
  let rec extractFromFormula (signature : Signature) formula : Signature =
    let allowed_sorts, m = signature
    match formula with
    | Top | Bot -> signature
    | Neg f ->
      extractFromFormula signature f
    | All ((_, sort), f)
    | Exi ((_, sort), f) ->
      let (allowed_sorts, pred_fun_arities) = extractFromFormula signature f
      Set.add sort allowed_sorts, pred_fun_arities
    | Con (f1, f2)
    | Dis (f1, f2)
    | Imp (f1, f2) ->
      let m1 = extractFromFormula signature f1
      extractFromFormula m1 f2
    | Pred (pn, terms) ->
      match Map.tryFind pn m with
      | Some (None, sorts) when sorts.Length = terms.Length ->
        List.fold extractFromTerm signature terms
        
      | Some (None, sorts) -> failwithf "Predicate symbol %s was already recorded as having arity %i but is also used with arity %i" pn sorts.Length terms.Length
      | Some (Some _, _) -> failwithf "Predicate symbol %s was already recorded as a function symbol" pn
      | None -> List.fold extractFromTerm (allowed_sorts, (Map.add pn (None, List.init terms.Length (fun _ -> "Uni")) m)) terms
    | Eq (t1, t2) ->
      let m1 = extractFromTerm signature t1
      extractFromTerm m1 t2
  
  extractFromFormula (Set.empty, Map.empty) formula

let extractSignatureFromSequent antecedent_map succedent : Signature=
  Map.fold (fun (sorts, pred_fun_arities) _ f ->
    let sorts', pred_fun_arities' = extractSignature f
    Set.union sorts sorts',
    Map.fold (fun pred_fun_arities name (sort_opt, sorts) ->
      match Map.tryFind name pred_fun_arities with
      | Some _ -> pred_fun_arities
      | None -> Map.add name (sort_opt, sorts) pred_fun_arities
    ) pred_fun_arities pred_fun_arities'
  ) (extractSignature succedent) antecedent_map
 

let rec getFormulaSize f =
    match f with
    | Top | Bot | Pred _ | Eq _ -> 1
    | Neg f
    | All (_, f)
    | Exi (_, f) ->
      getFormulaSize f + 1
    | Con (f1, f2)
    | Dis (f1, f2)
    | Imp (f1, f2) ->
        getFormulaSize f2 + getFormulaSize f1 + 1

let rec getPreds (formula : Formula) : PredName Set = 
    match formula with
    | Pred (n, _) -> Set.singleton n
    | Con (f1, f2) | Dis (f1, f2) | Imp (f1, f2) -> Set.union (getPreds f1) (getPreds f2)
    | Neg f -> getPreds f
    | Bot | Top -> Set.empty
    | _ -> failwithf "getVars only expects propositional formulas but got %s" (ppFormula formula)

let rec isFormulaPropositional (formula : Formula) : bool =
  match formula with
  | Top | Bot | Pred (_, []) -> true
  | Neg p -> isFormulaPropositional p
  | Con (p1, p2) | Dis (p1, p2) | Imp (p1, p2) -> (isFormulaPropositional p1) && (isFormulaPropositional p2)
  | Pred _ | All _ | Exi _ | Eq  _ -> false

let rec isSequentPropositional (antecedent_map : Map<AssumpName, Formula>) (succedent : Formula): string option =
  Map.toList antecedent_map
  |> List.map snd
  |> List.fold (fun s_opt f ->
    match s_opt with
    | Some _ -> s_opt
    | None when (isFormulaPropositional f) -> None
    | _ -> Some (sprintf "Assumption %s is not propositional." (ppFormula f))
  ) None
  |> (function
      | Some s -> Some s
      | None ->
        if isFormulaPropositional succedent then None
        else Some (sprintf "Succedent %s is not propositional." (ppFormula succedent))
    )
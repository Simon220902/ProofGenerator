module LambdaPrettyPrinter

open ProofSyntax
open ProofChecker
open Substitute
open NewNameFunctions

(*
  Goals:
  - Ensuring "minimal syntax" is sufficient we want to be able to do Bi-directional type-checking.
  - Be more aware of what is needed in a proof syntax.
  - Be able to print out proofs in lambda syntax.
*)

type LambdaIntro =
  | Tuple of LambdaIntro * LambdaIntro
  | ExiTuple of Term * LambdaIntro //[Term, LambdaIntro] 
  | ExiElim of VarName * AssumpName * LambdaElim * LambdaIntro // let [VarName, AssumpName] = LambdaElim in LambdaIntro
  | LambdaImp of AssumpName * LambdaIntro
  | LambdaNeg of AssumpName * LambdaIntro
  | LambdaPBC of AssumpName * LambdaIntro // It will be difficult to actually see what this proves but let's try it here.
  | LambdaAll of VarName * LambdaIntro
  | Inl of LambdaIntro
  | Inr of LambdaIntro
  | Case of LambdaElim * (AssumpName * LambdaIntro) * (AssumpName * LambdaIntro)
  | Unit
  | Abort of LambdaElim
  | ElimTerm of LambdaElim
  | Refl

and LambdaElim =
  | Hyp of AssumpName
  | AppImp of LambdaElim * LambdaIntro
  | AppNeg of LambdaElim * LambdaIntro
  | AppAll of LambdaElim * Term
  | Fst of LambdaElim
  | Snd of LambdaElim
  // | Coercion of LambdaIntro * Formula
  // We will use the Cut rule instead of coercion.
  // let AssumpName : Formula = LambdaIntro in LambdaElim
  | Let of AssumpName * Formula * LambdaIntro * LambdaElim // We are unsure whether the last proof should be an intro or elim
  // This comes from ATP p. 129
  | Subst of (VarName * Formula) * LambdaElim * LambdaIntro // Subst ((x, A), LambdaElim{is a proof of s=t}, LambdaIntro{is a proof of [s/x]A} ==> [t/x]A
  // Necessary for normalized 
  | Subst' of (VarName * Formula) * LambdaElim * LambdaIntro // Subst ((x, A), LambdaElim{is a proof of s=t}, LambdaIntro{is a proof of [t/x]A} ==> [s/x]A

let rec proofToIntro signature parameters (antecedents : Map<AssumpName, Formula>) proof : LambdaIntro =
  let ptI = proofToIntro signature parameters antecedents
  let ptE = proofToElim signature parameters antecedents
  match proof with
  | Assumption _ | ImpE  _ | NegE _ | ConE1 _ | ConE2 _ | Cut _ | AllE _ | EqE _ -> ElimTerm (ptE proof)
  | ConI  (p1, p2) -> Tuple (ptI p1, ptI p2)
  | DisE  (dis_p, (a1, p1), (a2, p2)) ->
    let (f1, f2) = match cp_consistency true signature parameters antecedents dis_p with Dis (f1, f2) -> (f1, f2) | _ ->  failwith "LambdaIntro failed for DisE"
    let t1 = proofToIntro signature parameters (Map.add a1 f1 antecedents) p1
    let t2 = proofToIntro signature parameters (Map.add a2 f2 antecedents) p2
    Case (ptE dis_p, (a1, t1), (a2, t2))
  | DisI1 (p, _) -> Inl (ptI p)
  | DisI2 (_, p) -> Inr (ptI p)
  | ImpI  ((a, f), p) ->
    let t = proofToIntro signature parameters (Map.add a f antecedents) p
    LambdaImp (a, t)
  | NegI  ((a, f), p) ->
    let t = proofToIntro signature parameters (Map.add a f antecedents) p
    LambdaNeg (a, t)
  | PBC   ((a, f), p) ->
    let t = proofToIntro signature parameters (Map.add a f antecedents) p
    LambdaPBC (a, t)
  | BotE  (p, f) -> Abort (ptE p)
  | TopI -> Unit
  | ExiE (u, pe, (x, pi)) ->
    let te = ptE pe
    let ti =
      let fe = cp_consistency true signature parameters antecedents pe
      match fe with
      | Exi ((x', _), f) -> // THIS WAS COPIED AND ALTERED FROM CHECK!
        match Map.tryFind x parameters with
        | Some _ -> failwith "ExiE fail 1"
        | None ->
          let antecedents' = Map.add u (substitute (Var x) x' f) antecedents
          let parameters' = Map.add x "Uni" parameters
          proofToIntro signature parameters' antecedents' pi
      | not_exi_f -> failwith "ExiE fail 2"
    ExiElim (x, u, te, ti)
  | ExiI (f, p, t, v) ->  ExiTuple (t, ptI p)
  | AllI (((v1, sort), p), v2) ->
    let parameters' = Map.add v1 "Uni" parameters
    LambdaAll (v1, proofToIntro signature parameters' antecedents p)
  | EqI _ -> Refl

and proofToElim pred_fun_arities active_variables (antecedents : Map<AssumpName, Formula>) proof : LambdaElim =
  let ptI = proofToIntro pred_fun_arities active_variables antecedents
  let ptE = proofToElim pred_fun_arities active_variables antecedents
  match proof with
  | Assumption assump_name -> Hyp assump_name
  | ImpE (p1, p2) -> AppImp (ptE p1, ptI p2)
  | NegE (p1, p2) -> AppNeg (ptE p2, ptI p1)
  | ConE1 p -> Fst (ptE p)
  | ConE2 p -> Snd (ptE p)
  | AllE (p, t) -> AppAll (ptE p, t)
  | Cut   (pf, (af, f, pb)) ->
    let tb = proofToElim pred_fun_arities active_variables (Map.add af f antecedents) pb
    Let (af, f, ptI pf, tb)
  | ConI  _  | DisE  _| DisI1 _ | DisI2 _ | ImpI  _ | NegI _ | BotE _ | TopI | PBC _ | ExiE _ | ExiI _ | AllI _ | EqI _ ->
    let free_assump_name = pickFreeAssumptionName [proof] "coercion_hyp"
    let f = cp_consistency true pred_fun_arities active_variables antecedents proof
    let t = ptI proof
    Let (free_assump_name, f, t, Hyp free_assump_name)
  | EqE ((x, f), p_s_eq_t, p_f_s) ->
    Subst ((x, f), ptE p_s_eq_t, ptI p_f_s)

let rec ppLambdaIntro (lI : LambdaIntro) : string =
  let pplI = ppLambdaIntro
  let pplE = ppLambdaElim
  match lI with
  | Tuple (li1, li2) -> sprintf "(%s, %s)" (pplI li1) (pplI li2)
  | ExiTuple (t, li) -> sprintf "[%s, %s]" (ppTerm t) (pplI li)
  | ExiElim (x, u, le, li) -> sprintf "let [%s, %s] = %s in %s" x u (pplE le) (pplI li)
  | LambdaImp (x, li) -> sprintf "(\\%s.%s)" x (pplI li)
  | LambdaNeg (x, li) -> sprintf "(mu %s.%s)" x (pplI li)
  | LambdaPBC (x, li) -> sprintf "(PBC %s.%s)" x (pplI li)
  | LambdaAll (x, li) -> sprintf "(?%s.%s)" x (pplI li)
  | Inl li -> sprintf "inl(%s)" (pplI li)
  | Inr li -> sprintf "inr(%s)" (pplI li)
  | Case (le, (a1, li1), (a2, li2)) -> sprintf "case(%s, %s.%s, %s.%s)" (pplE le) a1 (pplI li1) a2 (pplI li2) 
  | Unit -> "()"
  | Abort le -> sprintf "abort(%s)" (pplE le)
  | ElimTerm le -> pplE le
  | Refl -> "refl"

and ppLambdaElim (lE : LambdaElim) : string =
  let pplI = ppLambdaIntro
  let pplE = ppLambdaElim
  match lE with
  | Hyp h -> h
  | AppImp (le, li) -> sprintf "(%s %s)" (pplE le) (pplI li)
  | AppNeg (le, li) -> sprintf "(%s * %s)" (pplE le) (pplI li)
  | AppAll (le, t) -> sprintf "(%s ! %s)" (pplE le) (ppTerm t)
  | Fst le -> sprintf "(fst %s)" (pplE le)
  | Snd le -> sprintf "(snd %s)" (pplE le)
  | Let (x, f, li, le) -> sprintf "let %s : %s = %s in %s" x (ppFormula f) (pplI li) (pplE le)
  | Subst ((x, f), le, li) ->
    sprintf "subst{%s.%s}(%s, %s)" x (ppFormula f) (pplE le) (pplI li)
  | Subst' ((x, f), le, li) ->
    sprintf "subst'{%s.%s}(%s, %s)" x (ppFormula f) (pplE le) (pplI li)

(*
Theorem 3.4 (Bi-Directional Type-Checking)
1. Given Γ↓, I, and A. Then either Γ↓ ⊢+ I :A⇑ or not.
2. GivenΓ↓ andE. TheneitherthereisauniqueAsuchthatΓ↓ ⊢+ E:A↓ or there is no such A.
*)

// WE DON'T CHECK FOR CONSISTENCY OF VARIABLES :O

let rec infer antecedents (lE : LambdaElim) : Formula option =
  match lE with
  | Hyp h ->
    match Map.tryFind h antecedents with
    | Some f -> Some f
    | None ->
      printfn "Could not find antecedent %s." h
      None
  | AppImp (le, li) ->
      match infer antecedents le with
      | Some (Imp (f1, f2)) ->
        if check antecedents li f1 then Some f2
        else
          printfn "RHS of AppImp %s did not have the correct type." (ppFormula f2)
          None
      | Some f ->
        printfn "LHS of AppImp %s did not result in a term with type implication but instead %s." (ppLambdaElim le) (ppFormula f)
        None
      | None ->
        printfn "LHS of AppImp %s did not result in a formula." (ppLambdaElim le)
        None
  | AppNeg (le, li) ->
      match infer antecedents le with
      | Some (Neg f) ->
        if check antecedents li f then Some Bot
        else
          printfn "Proof of non-negated term %s was not %s." (ppLambdaIntro li) (ppFormula f)
          None
      | Some f ->
        printfn "Proof of negated term was not a negated formula but %s." (ppFormula f)
        None
      | None ->
        printfn "Proof of AppNeg %s did not result in a formula." (ppLambdaElim le)
        None
  | AppAll (le, t) ->
    match infer antecedents le with
    | Some (All ((x, _), f)) -> Some (substitute t x f)
    | Some f ->
      printfn "ForAll term in AppAll was not a universal quantifier but was %s" (ppFormula f)
      None
    | None ->
      printfn "Could not find type of ForAll term in AppAll (%s)" (ppLambdaElim le)
      None
  | Fst le ->
    match infer antecedents le with
    | Some (Con (f1, _)) -> Some f1
    | Some f -> 
      printfn "Subproof of Fst resulted in %s not a conjunction." (ppFormula f)
      None
    | None ->
      printfn "Could not find type of term (%s) of Fst." (ppLambdaElim le)
      None
  | Snd le ->
    match infer antecedents le with
    | Some (Con (_, f2)) -> Some f2
    | Some f -> 
      printfn "Subproof of Snd resulted in %s not a conjunction." (ppFormula f)
      None
    | None ->
      printfn "Could not find type of term (%s) of Snd." (ppLambdaElim le)
      None
  | Let (a, f, li, le) ->
    if check antecedents li f then infer (Map.add a f antecedents) le
    else
      printfn "Let proof being bound (%s) did not have the correct type %s" (ppLambdaIntro li) (ppFormula f)
      None
  | Subst ((x, f), le, li) ->
    match infer antecedents le with
    | Some (Eq (s,t)) ->
      let f1 = substitute s x f
      if check antecedents li f1 then Some (substitute t x f)
      else
        printfn "Second term of subst (%s) did not have type %s" (ppLambdaIntro li) (ppFormula f1)
        None
    | Some f' ->
      printfn "First term of subst was expected to be equality but had type %s" (ppFormula f')
      None
    | None ->
      printfn "First term of subst did not result in a formula."
      None
  | Subst' ((x, f), le, li) ->
    match infer antecedents le with
    | Some (Eq (s,t)) ->
      let f1 = substitute t x f
      if check antecedents li f1 then Some (substitute s x f)
      else
        printfn "Second term of subst' (%s) did not have type %s" (ppLambdaIntro li) (ppFormula f1)
        None
    | Some f' ->
      printfn "First term of subst' was expected to be equality but had type %s" (ppFormula f')
      None
    | None ->
      printfn "First term of subst' did not result in a formula."
      None

and check antecedents (lI : LambdaIntro) (res : Formula) : bool =
  match lI with
  | Tuple (li1, li2) ->
    match res with
    | Con (f1, f2) ->
      if check antecedents li1 f1 then
        if check antecedents li2 f2 then true
        else
          printfn "Second term of tuple (%s) did not have type %s" (ppLambdaIntro li2) (ppFormula f2)
          false
      else
        printfn "First term of tuple (%s) did not have type %s" (ppLambdaIntro li1) (ppFormula f1)
        false
    | _ ->
      printfn "IntroTerm was Tuple but expected formula was %s" (ppFormula res)
      false
  | ExiTuple (t, li) ->
    match res with
    | Exi ((x, _), f) -> check antecedents li (substitute t x f)
    | _ ->
      printfn "IntroTerm was ExiTuple but expected formula was %s" (ppFormula res)
      false
  | ExiElim (x, a, le, li) ->
    match infer antecedents le with
    | Some (Exi ((x', _), f)) ->
      // A bit unsure about this one?
      let f' = (substitute (Var x) x' f)
      check (Map.add a f' antecedents) li res
    | Some f ->
      printfn "ExiElim expects ElimTerm to be an existential quantifier but was %s" (ppFormula f)
      false
    | None ->
      printfn "Type of first term of ExiElim (%s) could not be found" (ppLambdaElim le)
      false
  | LambdaImp (a, li) ->
    match res with
    | Imp (f1, f2) ->
      check (Map.add a f1 antecedents) li f2
    | _ ->
      printfn "IntroTerm was LambdaImp but expected formula was %s" (ppFormula res)
      false
  | LambdaNeg (a, li) ->
    match res with
    | Neg f ->
      check (Map.add a f antecedents) li Bot
    | _ ->
      printfn "IntroTerm was LambdaNeg but expected formula was %s" (ppFormula res)
      false
  | LambdaPBC (a, li) -> check (Map.add a (Neg res) antecedents) li Bot
  | LambdaAll (x, li) ->
    match res with
    | All ((x', _), f) ->
      check antecedents li (substitute (Var x) x' f)
    | _ ->
      printfn "IntroTerm was LambdaAll but expected formula was %s" (ppFormula res)
      false
  | Inl li ->
    match res with
    | Dis (f, _) -> check antecedents li f
    | _ ->
      printfn "IntroTerm was Inl but expected formula was %s" (ppFormula res)
      false
  | Inr li ->
    match res with
    | Dis (_, f) -> check antecedents li f
    | _ ->
      printfn "IntroTerm was Inr but expected formula was %s" (ppFormula res)
      false
  | Case (le, (a1, li1), (a2, li2)) ->
    match infer antecedents le with
    | Some (Dis (f1, f2)) ->
      if check (Map.add a1 f1 antecedents) li1 res then
        if check (Map.add a2 f2 antecedents) li2 res then true
        else
          printfn "Case second disjunct term (%s) did not have type %s" (ppLambdaIntro li2) (ppFormula res)
          false
      else
        printfn "Case first disjunct term (%s) did not have type %s" (ppLambdaIntro li1) (ppFormula res)
        false
    | Some f ->
      printfn "Case expects ElimTerm to be a disjunction but was %s" (ppFormula f)
      false
    | None ->
      printfn "Type of first term of Case (%s) could not be found" (ppLambdaElim le)
      false
  | Unit ->
    match res with
    | Top -> true
    | _ ->
      printfn "IntroTerm was Unit but expected formula was %s" (ppFormula res)
      false
  | Abort le ->
    match infer antecedents le with
    | Some Bot -> true
    | Some f ->
      printfn "Abort expects ElimTerm to be Bot but was %s" (ppFormula f)
      false
    | None ->
      printfn "Type of ElimTerm of Abort (%s) could not be found" (ppLambdaElim le)
      false
  | ElimTerm le ->
    match infer antecedents le with
    | Some f ->
      if res = f then true
      else
        printfn "Case expects ElimTerm to be %s but was %s" (ppFormula res) (ppFormula f)
        false
    | None ->
      printfn "Type of term of ElimTerm (%s) could not be found" (ppLambdaElim le)
      false
  | Refl ->
    match res with
    | Eq (t1, t2) ->
      if t1 = t2 then true
      else
        printfn "IntroTerm was Refl but the two terms of equality were not the same %s" (ppFormula res)
        false
    | _ ->
      printfn "IntroTerm was Refl but expected formula was %s" (ppFormula res)
      false



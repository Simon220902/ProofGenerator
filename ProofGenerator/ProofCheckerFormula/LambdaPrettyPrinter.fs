module LambdaPrettyPrinter

open ProofSyntax


type Lambda =
  | Hyp of AssumpName
  | Tuple of Lambda * Lambda
  | Fst of Lambda
  | Snd of Lambda
  (*
    ??? Should Inl/Inr be parameterized with A? (As is done on p. 23)
    On p. 24 Inl and Inr have the annotation for the other element exactly as we have!!!
  *)
  // | Inl of Lambda // I decided against having it on case because it makes translation harder
  // | Inr of Lambda
  // | Case of Lambda * (AssumpName * Formula * Lambda) * (AssumpName * Formula * Lambda)
  | Inl of Formula * Lambda //The "righ" formula
  | Inr of Formula * Lambda //The "left" formula
  | Case of Lambda * (AssumpName * Lambda) * (AssumpName * Lambda)
  // | Mu of AssumpName * Lambda //I THINK THIS IS WRONG? (WE MIXED UP MU AND NEGAPP)
  | Mu of AssumpName * Lambda
  | Unit
  // | NegApp of Lambda * Lambda * Formula //I THINK THIS IS WRONG?
  | NegApp of Lambda * Lambda
  | Abort of Lambda // ??? I guess we also need the Formula here but I will wait to add it!
  | LambdaImp of AssumpName * Lambda
  | ImpApp of Lambda * Lambda * Formula // Imp (A, B), we neeed A.
  | Let of Lambda * AssumpName * Formula * Lambda // ??? I guess we also need the formula
  | LambdaPBC of AssumpName * Lambda
  | LambdaAll of VarName * Lambda
  | AllApp of Lambda * Term
  | ExiIntro of Term * Lambda
  | ExiElim of VarName * AssumpName * Lambda * Lambda // THIS let [x, u] = E in I WOULD BE ExiElim (x, u, E, I)
  | Refl // ??? Should it be annotated with the term?
  | Subst of VarName * Formula * Lambda * (Term * Term) * Lambda // x', P, Gamma |- x = y, x, y, Gamma |- P[x/x'] (results in P[y/x'])


let rec proofToLambda proof =
  let ptl = proofToLambda
  match proof with
  | Assumption a -> Hyp a
  | ConE1 p -> Fst (ptl p)
  | ConE2 p -> Snd (ptl p)
  | ConI  (p1, p2) -> Tuple (ptl p1, ptl p2)
  | DisE  (dis_p, (a1, p1), (a2, p2)) -> Case (ptl dis_p, (a1, ptl p1), (a2, ptl p2))
  | DisI1 (p, f) -> Inl (f, ptl p)
  | DisI2 (f, p) -> Inr (f, ptl p)
  // | ImpE  (imp_p, p) -> ImpApp (ptl imp_p, ptl p, AFORMULA) // we don't have AFORMULA!
  | ImpI  ((a, f), p) -> LambdaImp (a, ptl p)
  | NegE  (p, neg_p) -> NegApp (ptl p, ptl neg_p)
  | NegI  ((a, f), p) -> Mu (a, ptl p)
  | BotE  (p, f) -> Abort (ptl p)
  | TopI -> Unit
  | Cut   (p1, (a, f, p2)) -> Let (ptl p1, a, f, ptl p2)
  | PBC   ((a,f), p) -> LambdaPBC (a, ptl p)
  | ExiE  (a, exi_p, (v, p)) -> ExiElim (v, a, ptl exi_p, ptl p)
  | ExiI  (f, p, t, v) -> ExiIntro (t, ptl p)
  | AllE  (p, t) -> AllApp (ptl p, t)
  | AllI  ((v1, p), v2) -> LambdaAll (v1, ptl p)
  | EqI   t -> Refl
  // | EqE   ((f, v), eq_p, p) -> Subst of VarName * Formula * Lambda * (Term * Term) * Lambda // WE don't know the two terms!!
  | ImpE _ -> failwith "ImpE not implemented properly yet"
  | EqE _ -> failwith "EqE not implemented properly yet"

(*

1. Given Γ↓, I, and A. Then either Γ↓ ⊢+ I :A⇑ or not. (ATP p. 35)

  What is the goal of check?
  We give it the sequent Gamma |- P, and then it should be able to proof check down the tree.
  
  We can do this with the current scheme basically!
*)


(*

2. Given Γ↓ and E. Then either there is a unique A such that Γ↓ ⊢+ E:A↓ or there is no such A. (ATP p. 35)

  What is the goal of infer?
  Given the antecedents and the proof then there is either a unique A or not.

  I don't know if we can actually do this?
  This will also require Cases being typed?
*)

// type Lambda =
//   | Hyp of AssumpName
//   | Tuple of Lambda * Lambda
//   | Fst of Lambda
//   | Snd of Lambda
//   (*
//     ??? Should Inl/Inr be parameterized with A? (As is done on p. 23)
//     On p. 24 Inl and Inr have the annotation for the other element exactly as we have!!!
//   *)
//   | Inl of Formula * Lambda
//   | Inr of Formula * Lambda
//   | Case of Lambda * (AssumpName * Lambda) * (AssumpName * Lambda)
//   | Mu of AssumpName * Lambda // ??? This also needs the formula
//   | Unit
//   | NegApp of Lambda * Lambda //* on p. 23
//   | Abort of Lambda // ??? I guess we also need the Formula here but I will wait to add it!
//   | LambdaImp of AssumpName * Lambda
//   | ImpApp of Lambda * Lambda
//   | Let of Lambda * AssumpName * Lambda // ??? I guess we also need the formula
//   | LambdaPBC of AssumpName * Lambda // ??? I guess we also need the formula here
//   | LambdaAll of VarName * Lambda
//   | AllApp of Lambda * Term
//   | ExiIntro of Term * Lambda
//   | ExiElim of VarName * AssumpName * Lambda * Lambda // THIS let [x, u] = E in I WOULD BE ExiElim (x, u, E, I)
//   | Refl // ??? Should it be annotated with the term?
//   | Subst of VarName * Formula * Lambda * Lambda // x', P, Gamma |- x = y, Gamma |- P[x/x'] (results in P[y/x'])

// (*
//   If we have the type of the assumptions always, is that then sufficient? (Then can we elide the second formula in DisI1/2?)
// *)

// (*
//   Ok so it seems that in annotating it sufficiently to be able to do inference we end up with an equivalent syntax as we already have.
//   I don't know if what we should possibly also try is to separate them into INTRO and ELIM rules?
//   - What would this accomplish? hmm not sure?
//   What outher avenues?
//   - We could just pretty print with possible type annotations
//   - - This would also require doing somehting equivalent to inference along the way, but would probably be nice?
//   - - - And this would also require having the assumptions.
//   - - If we made the syntax more sparse we would need to have some kind of ANYTHING type i.e. type variable, but then we would need to do unification, which Filinski said shouldn't be necessary?
// *)


// (*
//   let proofToLambda proof : Lambda =
//     let ptl = proofToLambda
//     match proof with 
//     | Assumption a -> Hyp a
//     | ConE1 p -> Fst (ptl p)
//     | ConE2 p -> snd (ptl p)
//     | ConI  (p1, p2) -> Tuple (ptl p1, ptl p2)
//     | DisE  (dis_p, (a1, p1), (a2, p2)) -> Case (ptl dis_p, (a1, ptl p1), (a2, ptl p2))
//     | DisI1 (p1, f2) -> Inl (f2, ptl p1)
//     | DisI2 (f1, p2) -> Inr (f1, ptl p2)
//     | ImpE  (p1, p2) -> ImpApp (ptl p1, ptl p2)
//     | ImpI  ((a, f), p) -> LambdaImp (a, ptl p)
//     | NegE  (p1, p2) -> NegApp (ptl p1, ptl p2)
//     | NegI  ((a, f), p) -> Mu (a, ptl p)
//     | BotE  (p, f) -> Abort (ptl p)
//     | TopI -> Unit
//     | Cut   (p1, (a, f, p2)) -> Let (ptl p1, a, ptl p2)
//     | PBC   ((a, f), p) -> LambdaPBC (a, ptl p)
//     | ExiE  (a, exi_p, (v, p)) -> ExiElim (v, a, ptl exi_p, ptl p) // let [x, u] = E in I
//     | ExiI  (f, p, t, v) -> 
//     | AllE  (p, t) -> AllApp (ptl p, t)
//     | AllI  ((v1, p), v2) -> LambdaAll (v1, ptl p)
//     | EqI   t -> Refl
//     | EqE   ((f, v), eq_p, p) -> Subst (v, f, ptl eq_p, ptl p)
// *)

// (*
//   Do bi-directional type checking!


//   let reportMistmatch term formula = failwith "There was a mismatch between formula %s and term %A" (ppFormula formula) term

//   let check gamma term formula =
//   let c = check gamma
//   match (term, formula) with
//   | (Hyp a, f) ->
//     match Map.tryFind with
//     | Some f' when f = f' -> true
//     | Some f' ->
//       printfn "Expected type of hypothesis %s did not match %s" (ppFormula f) (ppFormula f')
//       false
//   | (Tuple (l1, l2), Con (f1, f2)) -> (c l1 f1) && (c l2 f2)
//   | (Fst l, f) ->
//   | Snd of Lambda
//   | Inl of Lambda // ??? Should Inl/Inr be parameterized with A? (As is done on p. 23)
//   | Inr of Lambda
//   | Case of Lambda * (AssumpName * Lambda) * (AssumpName * Lambda)
//   | Mu of AssumpName * Lambda
//   | Unit
//   | NegApp of Lambda * Lambda //* on p. 23
//   | Abort of Lambda // ??? I guess we also need the Formula here but I will wait to add it!
//   | LambdaImp of AssumpName * Lambda
//   | ImpApp of Lambda * Lambda
//   | Let of Lambda * AssumpName * Lambda // ??? I guess we also need the formula
//   | LambdaPBC of AssumpName * Lambda // ??? I guess we also need the formula here
//   | LambdaAll of VarName * Lambda
//   | AllApp of Lambda * Term
//   | ExiIntro of Term * Lambda
//   | ExiElim of VarName * AssumpName * Lambda * Lambda // THIS let [x, u] = E in I WOULD BE ExiElim (x, u, E, I)
//   | Refl // ??? Should it be annotated with the term?
//   | Subst of VarName * Formula * Lambda * Lambda // x', P, Gamma |- x = y, Gamma |- P[x/x'] (results in P[y/x'])
// *)
// let infer gamma term : Formula =
//   let i = infer gamma
//   match term with
//   | Hyp a ->
//     match Map.tryFind a gamma with
//     | Some f -> f
//     | None -> failwith "Hypothesis %s was not in antecedents" a
//   | Tuple (l1, l2) -> Con (i l1, i l2)
//   | Fst l ->
//     match i l with
//     | Con (f, _) -> f
//     | f -> failwith "Term %A expected inner-term to be a conjunction but was %s" term (ppFormula f)
//   | Snd l ->
//     match i l with
//     | Con (_, f) -> f
//     | f -> failwith "Term %A expected inner-term to be a conjunction but was %s" term (ppFormula f)
//   | Inl (f, l) -> Dis (f, i l)
//   | Inr (f, l) -> Dis (i l, f)
//   | Case (dis_l, (a1, l1), (a2, l2)) ->
//     match i dis_l with
//     | Dis (f1, f2) ->
//       let gamma1 = Map.add a1 f1 gamma
//       let gamma2 = Map.add a2 f2 gamma
//       match (infer gamma1 l1, infer gamma2 l2) with
//       | (f, f') when f = f' -> f
//       | (f, f') -> failwith "The two subterms of %A expected to prove the same formula but proved %s and %s respectively" term (ppFormula f) (ppFormula f')
//     | f -> failwith "Term %A expected to be a disjunction but was %s" dis_l (ppFormula f)
//   | Mu (a, l) -> of AssumpName * Lambda
//   | Unit -> Top
//   | NegApp of Lambda * Lambda //* on p. 23
//   | Abort of Lambda // ??? I guess we also need the Formula here but I will wait to add it!
//   | LambdaImp of AssumpName * Lambda
//   | ImpApp of Lambda * Lambda
//   | Let of Lambda * AssumpName * Lambda // ??? I guess we also need the formula
//   | LambdaPBC of AssumpName * Lambda // ??? I guess we also need the formula here
//   | LambdaAll of VarName * Lambda
//   | AllApp of Lambda * Term
//   | ExiIntro of Term * Lambda
//   | ExiElim of VarName * AssumpName * Lambda * Lambda // THIS let [x, u] = E in I WOULD BE ExiElim (x, u, E, I)
//   | Refl // ??? Should it be annotated with the term?
//   | Subst of VarName * Formula * Lambda * Lambda // x', P, Gamma |- x = y, Gamma |- P[x/x'] (results in P[y/x'])






let rec ppLambdaTerm proof =
  let ppl = ppLambdaTerm
  match proof with
  | Assumption a -> a
  | ConE1 p -> sprintf "(fst %s)" (ppl p)
  | ConE2 p -> sprintf "(snd %s)" (ppl p)
  | ConI  (p1, p2) -> sprintf "(%s, %s)" (ppl p1) (ppl p2)
  | DisE  (disp, (a1, p1), (a2, p2)) ->
    sprintf "case(%s, %s.%s, %s.%s)" (ppl disp) a1 (ppl p1) a2 (ppl p2)
  | DisI1 (p1, f2) -> sprintf "inl(%s)" (ppl p1)
  | DisI2 (f1, p2) -> sprintf "inr(%s)" (ppl p2)
  | ImpE  (p1, p2) -> sprintf "(%s %s)" (ppl p1) (ppl p2)
  | ImpI  ((a, f), p) -> sprintf "(\\%s.%s)" a (ppl p)
  | NegE  (p, negp) -> sprintf "(%s * %s)" (ppl negp) (ppl p)
  | NegI  ((a, f), p) -> sprintf "(mu %s.%s)" a (ppl p)
  | BotE  (p, f) -> sprintf "abort(%s, %s)" (ppl p) (ppFormula f)
  | TopI -> "T"
  | Cut   (pa, (a, fa, pb)) -> sprintf "let %s=%s in %s" a (ppl pa) (ppl pb)
  | PBC   ((a, f), p) -> sprintf "(PBC %s.%s)" a (ppl p)
  | ExiE  (a, p1, (v, p2)) -> sprintf "let [%s, %s]=%s in %s" v a (ppl p1) (ppl p2)
  | ExiI  (f, p, t, v) -> sprintf "[%s, %s]" (ppTerm t) (ppl p)
  | AllE  (p, t) -> sprintf "(%s!%s)" (ppl p) (ppTerm t)
  | AllI  ((v1, p), v2) -> sprintf "(?%s.%s)" v1 (ppl p)
  | EqI   t -> sprintf "(refl %s)" (ppTerm t)
  | EqE   ((f, v), p1, p2) -> sprintf "(subst %s %s %s)" v (ppl p1) (ppl p2) //THIS IS NOT QUITE RIGHT!
  // substitute x' in P via x = y for P[x/x'])


(*
Things that are still a bit cursed:
- Equality elimination! (Substitution variable doesn't really make sense?)
- ForAll introduction! (the final variable is not present in the inner expression?)
*)

// Trying to make fancy indentation
// let rec ppLambdaTerm' max_width indent_level proof : (string * ColWidth * Multiline) =
//   let indent_str = String.replicate indent_level "  "
//   let ppl = ppLambdaTerm' max_width indent_level
//   let ppli = ppLambdaTerm' max_width
//   let (proof_str, proof_w, m) =
//     match proof with
//     | Assumption a -> (a, a.Length, false)
//     | ConE1 p ->
//       let (p, p_w, m) = ppl p
//       (sprintf "(fst %s)" p, "(fst )".Length + p_w, m)
//     | ConE2 p ->
//       let (p, p_w, m) = ppl p
//       (sprintf "(snd %s)" p, "(snd )".Length + p_w, m)
//     | ConI  (p1, p2) ->
//       let (p1_s, p1_w, m1) = ppl p1 // WE DO THIS MAYBE MULTIPLE TIMES
//       let (p2_s, p2_w, m2) = ppl p2
//       if (p1_w+"(,".Length + p2_w+")".Length) > max_width || m1 || m2 then
//         let (p1_s, p1_w, m1) = ppli (indent_level+1) p1
//         let (p1_s, p2_w, m2) = ppli (indent_level+1) p2
//         (sprintf "(\n%s,\n%s\n%s)" p1 p2 indent_str, "(,".Length + (max p1_w p2_w), true)
//       else (sprintf "(%s,%s)" p1 p2, "(,)".Length + p1_w + p2_w, false)
//       // sprintf "(%s,%s)" (ppl p1) (ppl p2)
//     // | DisE  (disp, (a1, p1), (a2, p2)) ->
//     //   (sprintf "case(%s, %s.%s, %s.%s)" (ppl disp) a1 (ppl p1) a2 (ppl p2),
//     // | DisI1 (p1, f2) -> sprintf "inl(%s)" (ppl p1)
//     // | DisI2 (f1, p2) -> sprintf "inr(%s)" (ppl p2)
//     // | ImpE  (p1, p2) -> sprintf "(%s %s)" (ppl p1) (ppl p2)
//     // | ImpI  ((a, f), p) -> sprintf "(\\%s.%s)" a (ppl p)
//     // | NegE  (p, negp) -> sprintf "(%s * %s)" (ppl negp) (ppl p)
//     // | NegI  ((a, f), p) -> sprintf "(mu %s.%s)" a (ppl p)
//     // | BotE  (p, f) -> sprintf "abort(%s, %s)" (ppl p) (ppFormula f)
//     // | TopI -> "()"
//     // | Cut   (pa, (a, fa, pb)) -> sprintf "let %s=%s in %s" a (ppl pa) (ppl pb)
//     // | PBC   ((a, f), p) -> sprintf "(PBC %s.%s)" a (ppl p)
//     // | ExiE  (a, p1, (v, p2)) -> sprintf "let [%s, %s]=%s in %s" v a (ppl p1) (ppl p2)
//     // | ExiI  (f, p, t, v) -> sprintf "[%s, %s]" (ppTerm t) (ppl p)
//     // | AllE  (p, t) -> sprintf "(%s %s)" (ppl p) (ppTerm t)
//     // | AllI  ((v1, p), v2) -> sprintf "(\\%s.%s)" v2 (ppl p)
//     // | EqI   t -> sprintf "(refl %s)" (ppTerm t)
//     // | EqE   ((f, v), p1, p2) -> sprintf "(subst %s %s %s)" v (ppl p1) (ppl p2) //THIS IS NOT QUITE RIGHT!
//     |_ -> sprintf "!NOT IMPLEMENTED YET!"
//   (sprintf "%s%s" indent_str proof_str, proof_w, m)

// let ppLambdaTerm proof =
//   let (s, _, _) = ppLambdaTerm 50 0 proof
//   s
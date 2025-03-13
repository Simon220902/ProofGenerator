module LambdaPrettyPrinter

open ProofSyntax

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
  | AllE  (p, t) -> sprintf "(%s %s)" (ppl p) (ppTerm t)
  | AllI  ((v1, p), v2) -> sprintf "(\\%s.%s)" v2 (ppl p)
  | EqI   t -> sprintf "(refl %s)" (ppTerm t)
  | EqE   ((f, v), p1, p2) -> sprintf "(subst %s %s %s)" v (ppl p1) (ppl p2) //THIS IS NOT QUITE RIGHT!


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
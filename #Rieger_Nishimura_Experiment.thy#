theory Rieger_Nishimura_Experiment
imports Main
begin
(*
The below is specialized for IPC1.
*)

datatype F = Top | Bot | P | Neg "F" | Con "F" "F" | Dis "F" "F" | Imp "F" "F" 
datatype WorldTree = W "bool" "WorldTree list"

fun force1 :: "F \<Rightarrow> WorldTree \<Rightarrow> bool" where
"force1 Top _ = True" |
"force1 Bot _ = False" |
"force1 P (W b _) = b" |
"force1 (Con f1 f2) w = ((force1 f1 w) \<and> (force1 f2 w))" |
"force1 (Dis f1 f2) w = ((force1 f1 w) \<or> (force1 f2 w))" |
"force1 (Imp f1 f2) (W ps children) =
  ((\<not>(force1 f1 (W ps children)) \<or> (force1 f2 (W ps children)))
  \<and> (\<forall> child \<in> (set children). force1 (Imp f1 f2) child))" |
"force1 (Neg f) (W ps children) =
  (\<not>(force1 f (W ps children))  \<and> (\<forall> child \<in> (set children). (force1 (Neg f) child)))"


(* Checking Rieger-Nishimura Formulas and Theorem 4*)

(*
let rec phi_psi n : Formula*Formula = 
    if n = 1 then (Neg (Pred ("A", [])), Pred ("A", []))
    else
        let (phi_n_min_1, psi_n_min_1) = (phi_psi (n-1))
        (Imp (phi_n_min_1, psi_n_min_1), (Dis (phi_n_min_1, psi_n_min_1)))
*)
fun phi_psi :: "nat \<Rightarrow> (F * F)" where
"phi_psi 0 = undefined" |
"phi_psi (Suc 0) = (Neg P, P)" |
"phi_psi (Suc n) =
  (let (phi_n, psi_n) = (phi_psi n) in
  ((Imp phi_n psi_n), (Dis phi_n psi_n)))"

(*
let rec generateCanonicalCounterModel n : WorldTree =
    let gen = generateCanonicalCounterModel
    match n with
    | 1 -> B (Set.singleton "A", Set.empty)
    | 2 -> B (Set.empty, Set.empty)
    | 3 -> B (Set.empty, Set.singleton (gen 1))
    | n -> B (Set.empty, Set.ofList [gen (n-2); gen (n-3)])
*)
fun canonical_counter_model :: "nat \<Rightarrow> WorldTree" where
"canonical_counter_model 0 = undefined" |
"canonical_counter_model (Suc 0) = (W True [])" |
"canonical_counter_model (Suc (Suc 0)) = (W False [])" |
"canonical_counter_model (Suc (Suc (Suc 0))) = (W False [canonical_counter_model (Suc 0)])" |
"canonical_counter_model n = (W False [canonical_counter_model (n-2), canonical_counter_model (n-3)])"

fun depth :: "WorldTree \<Rightarrow> nat" where
"depth (W _ []) = (Suc 0) "|
"depth (W _ wts) = (
   let depths = map depth wts in foldl max (hd depths) (tl depths))"

definition ceil_div :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ceil_div a b = (if b = 0 then 0 else (a + b - 1) div b)"

theorem depth_of_canonical_model:
  "(n \<ge> 1) \<Longrightarrow> ((depth (canonical_counter_model n)) = (ceil_div n 2))"
  apply(induction n)
   apply(auto)
  apply(simp add: ceil_div_def)
  apply(simp add: canonical_counter_model)
(*
Theorem 4:
From: "The model checking problem for propositional intuitionistic logic with one variable is AC1-complete"
Theorem 4. ([14],cf.[8, Chap.6, Thm.8]) For every n and every k holds:
1. Hn,n|= \<psi>k iff n\<le>k (i.e. k\<in>{n,n+ 1,...}), and
2. Hn,n|= ϕk iff n<k or n= k+ 1 (i.e. k\<in>{n−1}\<union>{n+ 1,n+ 2,...}).
*)
(*
theorem RiegerNishimuraThm_4_1:
  "(n \<ge> (Suc 0)  \<and> n \<le> k) \<Longrightarrow>
   (let hn = canonical_counter_model n in
    let (_, psik) = phi_psi k in
    force1 psik hn)"
  apply(induction k)
   apply(auto)
*)
theorem RiegerNishimuraThm_4_1:
  assumes "n \<ge> 1" and "n \<le> k"
  shows "let hn = canonical_counter_model n;
             (_, psik) = phi_psi k
         in force1 psik hn"
  using assms
proof (induction k)
  case 0
  then show ?case by simp
next
  case (Suc k)
  then show ?case
  proof (cases "n = Suc k")
    case True
    then show ?thesis
      by (simp add: Suc.IH)
  next
    case False
    with Suc.prems have "n \<le> k \<or> n = Suc k" by arith
    then have "force1 (snd (phi_psi k)) (canonical_counter_model n)"
      using Suc.IH Suc.prems(1) by blast
    then show ?thesis
      by simp
  qed
qed

end
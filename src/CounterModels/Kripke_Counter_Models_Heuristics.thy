theory Kripke_Counter_Models_Heuristics
imports Main
begin
type_synonym prop_var = "nat"
datatype F = Top | Bot | P "prop_var" | Neg "F" | Con "F" "F" | Dis "F" "F" | Imp "F" "F" 
datatype WorldTree = W "prop_var set" "WorldTree list"
(*
This WorldTree datatype does not work in quite the same way as the one we have made in F#.

It assumes that prop_var sets are actually monotone.
*)

definition is_set_like :: "WorldTree \<Rightarrow> bool" where
"is_set_like t \<equiv> case t of W props children \<Rightarrow> distinct children"

fun is_monotone :: "WorldTree \<Rightarrow> bool" where
"is_monotone (W _ []) = True" |
"is_monotone (W ps children) =
  foldl (\<lambda> b child.
          (b \<and>
            (case child of
             W ps' children' \<Rightarrow> (ps \<subseteq> ps'))
             \<and> (is_monotone child)))
          True children"

fun force :: "F \<Rightarrow> WorldTree \<Rightarrow> bool" where
"force Top _ = True" |
"force Bot _ = False" |
"force (P i) (W ps _) = (i \<in> ps)" |
"force (Con f1 f2) w = ((force f1 w) \<and> (force f2 w))" |
"force (Dis f1 f2) w = ((force f1 w) \<or> (force f2 w))" |
"force (Imp f1 f2) (W ps children) =
  ((\<not>(force f1 (W ps children)) \<or> (force f2 (W ps children)))
  \<and> (\<forall> child \<in> (set children). force (Imp f1 f2) child))" |
"force (Neg f) (W ps children) =
  (\<not>(force f (W ps children))  \<and> (\<forall> child \<in> (set children). (force (Neg f) child)))"


(* No need for successive empty worlds *)
(*
theorem No_Successive_Empty_Worlds [simp]: "force f (W ps [W ps [W (ps' \<union> ps) children]]) = force f (W ps [W (ps' \<union> ps) children])"
  apply(induction f)
  apply(simp_all)
  done
*)
theorem No_Successive_Empty_Worlds:
  "force f (W ps [W ps [W (ps' \<union> ps) children]]) = force f (W ps [W (ps' \<union> ps) children])"
proof(induction f)
  case Top
  then show ?case by simp
next
  case Bot
  then show ?case by simp
next
  case (P x)
  then show ?case by simp
next
  case (Neg f)
  then show ?case by simp
next
  case (Con f1 f2)
  then show ?case by simp
next
  case (Dis f1 f2)
  then show ?case by simp
next
  case (Imp f1 f2)
  then show ?case by simp
qed




(*

value "(force (Con (P 1) (Neg (P 2))) (W {1} [W {1,2} []])) =
         (force (Con (P 1) (Neg (P 2))) (W {1} [W {1} [W {1,2} []]]))"


lemma force_Con_preserves:
  assumes c1_mono: "is_monotone c1"
      and c2_mono: "is_monotone c2"
      and w_c1_mono: "is_monotone (W ps (c1 # rest))"
      and w_c2_mono: "is_monotone (W ps (c2 # rest))"
      and IH1: "force f1 c1 = force f1 c2 \<Longrightarrow> force f1 (W ps (c1 # rest)) = force f1 (W ps (c2 # rest))"
      and IH2: "force f2 c1 = force f2 c2 \<Longrightarrow> force f2 (W ps (c1 # rest)) = force f2 (W ps (c2 # rest))"
      and eq: "force (Con f1 f2) c1 = force (Con f1 f2) c2"
  shows "force (Con f1 f2) (W ps (c1 # rest)) = force (Con f1 f2) (W ps (c2 # rest))"
  apply(auto)

theorem ReplaceSubTree:
  " is_monotone c1 \<Longrightarrow> is_monotone c2 \<Longrightarrow> is_monotone (W ps (c1#rest)) \<Longrightarrow> is_monotone (W ps (c2#rest)) \<Longrightarrow> 
    ((force f c1 = force f c2) \<Longrightarrow> (force f (W ps (c1#rest)) = force f (W ps (c2#rest))))"
proof(induction f)
  case Top
  then show ?case by simp
next
  case Bot
  then show ?case by simp
next
  case (P x)
  then show ?case by simp
next
  case (Con f1 f2)
  then show ?case by nitpick
next
  case (Dis f1 f2)
  then show ?case by nitpick
next
  case (Imp f1 f2)
  then show ?case by blast
next
  case (Neg f)
  then show ?case by simp
qed

value
"let c1 = [] in
 let c2 = [W {0, 1, 2, 4, 5, 6} []] in
 let f1 = Imp (P 5) (Con (P 5) (Imp (P 1) (P 2))) in
 let f2 = P 1 in
 let ps = {} in
 let ps' = {0, 5, 6} in
 let  ps1' = {1, 2, 4} in
 let ps2' = {1, 4} in
 let rest = [] in
 force (Imp f1 f2) (W ps [W (ps \<union> ps') (W (ps \<union> ps' \<union> ps1') c1 # W (ps \<union> ps' \<union> ps2') c2 # rest)])"

value
"let c1 = [] in
 let c2 = [W {0, 1, 2, 4, 5, 6} []] in
 let f1 = Imp (P 5) (Con (P 5) (Imp (P 1) (P 2))) in
 let f2 = P 1 in
 let ps = {} in
 let ps' = {0, 5, 6} in
 let  ps1' = {1, 2, 4} in
 let ps2' = {1, 4} in
 let rest = [] in
 force (Imp f1 f2) (W ps [W (ps \<union> ps') (W (ps \<union> ps' \<union> ps1') c1 # rest),
                  W (ps \<union> ps') (W (ps \<union> ps' \<union> ps2') c2 # rest)])"

theorem No_Branchings_After_Initial_World:
  "force f (W ps [W (ps \<union> ps') (W (ps \<union> ps' \<union> ps1') c1 # W (ps \<union> ps' \<union> ps2') c2 # rest)]) =
   force f (W ps [W (ps \<union> ps') (W (ps \<union> ps' \<union> ps1') c1 # rest),
                  W (ps \<union> ps') (W (ps \<union> ps' \<union> ps2') c2 # rest)])"
proof (induction f)
  case Top
  then show ?case by simp
next
  case Bot
  then show ?case by simp
next
  case (P x)
  then show ?case by simp
next
  case (Con f1 f2)
  then show ?case by simp
next
  case (Dis f1 f2)
  then show ?case by simp
next
  case (Imp f1 f2)
  then show ?case by nitpick
next
  case (Neg f)
  then show ?case by nitpick
qed
*)
(*
Okay so is there a formula that is not disproven by any of the following:
B (ø, ø)
B (Set.singleton p, ø)
B (ø, Set.singleton (B (Set.singleton p, ø)))
B (ø, Set.ofList [B (ø, ø); B (Set.singleton p, ø)])
B (ø, Set.ofList [B (ø, ø); B (ø, Set.singleton (B (Set.singleton p, ø)))]
And is disproven by:
W {} [W {0} [], W {} [W {0} [], W {} []]]
    0  0
  A/ A/
--0--0--0
*)
(*
Due to Rieger-Nishismura this is a dead-end (and wrong for that matter)
value "
let m0 = W {} [] in
let m1 = W {0} [] in
let m2 = W {} [W {0} []] in
let m3 = W {} [W {} [], W {0} []] in
let m4 = W {} [W {} [], W {} [W {0} []]] in
let comb = W {} [W {0} [], W {} [W {0} [], W {} []]] in
m0
"
definition m0 :: "WorldTree" where "m0 = W {} []"
definition m1 :: "WorldTree" where "m1 = W {0} []"
definition m2 :: "WorldTree" where "m2 = W {} [W {0} []]"
definition m3 :: "WorldTree" where "m3 = W {} [W {} [], W {0} []]"
definition m4 :: "WorldTree" where "m4 = W {} [W {} [], W {} [W {0} []]]"
definition comb :: "WorldTree" where "comb = W {} [W {0} [], W {} [W {0} [], W {} []]]"

fun amount_of_preds :: "nat \<Rightarrow> F \<Rightarrow> bool" where
"amount_of_preds _ Top = True" |
"amount_of_preds _ Bot = True" |
"amount_of_preds p (P x) = (x \<le> p)" |
"amount_of_preds p (Neg f') = (amount_of_preds p f')" |
"amount_of_preds p (Con f' f'') = ((amount_of_preds p f') \<and> (amount_of_preds p f''))" |
"amount_of_preds p (Dis f' f'') = ((amount_of_preds p f') \<and> (amount_of_preds p f''))" |
"amount_of_preds p (Imp f' f'') = ((amount_of_preds p f') \<and> (amount_of_preds p f''))"



lemma "(amount_of_preds 0 f) \<Longrightarrow>(is_monotone comb) \<Longrightarrow> ((\<not>(force f comb)) \<Longrightarrow> (\<not> (force f m0))\<or> (\<not> (force f m1))\<or> (\<not> (force f m2))\<or> (\<not> (force f m3)) \<or> (\<not> (force f m4)))"
  apply(induction f)
  using force.simps(1) apply blast
  using force.simps(2) apply blast
      apply (simp add: m0_def)
  apply(simp_all)
  

value "
let f = Con (P 0) (Neg (Imp Top (P 0))) in
let wt = W {0} [W {} []] in
force f m0"
(*
Maybe another approach: How can we prove that the four counter models from above are sufficient?
*)
*)


end
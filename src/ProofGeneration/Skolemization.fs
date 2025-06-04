module Skolemization

open ProofSyntax
open PNF
open ProofUtilityFunctions
open NewNameFunctions
open Substitute

let toSNF (formula : Formula) : Formula = 
    let formula_PCNF, toPCNFProof, fromPCNFProof = toPCNF formula
    let pred_fun_arities = extractPredFunArities formula_PCNF
    let parameters = extractParametersFormula formula_PCNF
    let taken_names = Set.union parameters (Map.toList pred_fun_arities |> List.map fst |> Set.ofList)
    let base_f_name = findFreeBaseName taken_names "f_SNF"
    let newFNameFun = makeNameIteratorFun base_f_name
    let rec toSNFFormula (newFNameFun : Unit -> FunName) (parameters : Set<VarName>) (v_to_f_map : Map<VarName, FunName * list<Term>>) (formula : Formula) : Formula = 
        let toSNFFormula = toSNFFormula newFNameFun
        let toSNFF = toSNFFormula parameters v_to_f_map
        match formula with
        | Exi ((v_name, sort), f) -> 
            let v_to_f_map' = Map.add v_name (newFNameFun (), parameters |> Set.map (fun vn -> Var vn) |> Set.toList) v_to_f_map
            toSNFFormula parameters v_to_f_map' f
        | All ((v_name, sort), f) -> 
            let parameters' = Set.add v_name parameters
            All ((v_name, sort), toSNFFormula parameters' v_to_f_map f)
        | Top -> formula
        | Bot -> formula
        | Neg f -> Neg (toSNFF f)
        | Con (f1, f2) -> Con (toSNFF f1, toSNFF f2)
        | Dis (f1, f2) -> Dis (toSNFF f1, toSNFF f2)
        | Imp (f1, f2) -> Imp (toSNFF f1, toSNFF f2)
        | Pred (pn, terms) -> 
            let terms' =
                Map.fold (fun terms' v_name (f_name, v_names) ->
                    List.map (fun t ->
                        termSub (Fun (f_name, v_names)) v_name t
                    ) terms'
                ) terms v_to_f_map
            Pred (pn, terms')   
        | Eq (t1, t2) -> 
            let t1' = 
                Map.fold (fun t1' v_name (f_name, v_names) ->
                    termSub (Fun (f_name, v_names)) v_name t1'
                ) t1 v_to_f_map
            let t2' = 
                Map.fold (fun t2' v_name (f_name, v_names) ->
                    termSub (Fun (f_name, v_names)) v_name t2'
                ) t2 v_to_f_map
            Eq (t1', t2')
    
    toSNFFormula newFNameFun  Set.empty Map.empty formula_PCNF


module ResolutionBasedProofGenerator

open ProofSyntax
open Resolution
open Skolemization
open NewNameFunctions
open Substitute
open CNF
open PNF
open InversionDerivation
open ProofUtilityFunctions

let moveAllQuantifiersInWards f_snf : Formula * (Proof -> Proof) =
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_MAQIW", makeVariableCreatorFun f_snf proof "x_MAQIW"
    let rec distribute formula vn =
        match formula with
        | Con (f1, f2) -> Con (distribute f1 vn, distribute f2 vn)
        | All _
        | Dis _ 
        | Pred _ | Neg (Pred _) 
        | Top    | Neg Top 
        | Bot    | Neg Bot -> All (vn, formula)
        | _ -> failwithf "distribute expects only clauses and literals but got %s" (ppFormula formula)
    
    let rec moveInwardsFormula formula : Formula =
        match formula with
        | All (vn, f') -> distribute (moveInwardsFormula f') vn
        | _ -> formula

    let rec distributeProof newAssumptionName newVariableName vn vn' formula proof : Proof =
        let distributeProof = distributeProof newAssumptionName newVariableName vn vn'
        match formula with
        | Con (f1, f2) ->
            ConI (distributeProof f1 (ConE1 proof), distributeProof f2 (ConE2 proof))
        | All _
        | Dis _ 
        | Pred _ | Neg (Pred _) 
        | Top    | Neg Top 
        | Bot    | Neg Bot ->   
            AllI ((vn', proof), vn)
        | _ -> failwithf "distribute expects only clauses and literals but got %s" (ppFormula formula)

    let rec moveInwardsProof newAssumptionName newVariableName formula proof : Proof =
        let moveInwardsProof = moveInwardsProof newAssumptionName newVariableName
        match formula with
        | All ((vn1, sort1), f'1) ->
            match f'1 with
            | All ((vn2, sort2), f'2) ->
                let vn' = newVariableName ()
                let f'_sub = substitute (Var vn') vn1 f'1
                let proof' = AllE (proof, Var vn') |> moveInwardsProof f'_sub
                moveInwardsProof (All ((vn1, sort1), moveInwardsFormula f'1)) (AllI (((vn', sort1), proof'), vn1))
            | _ -> 
                let vn' = newVariableName ()
                distributeProof newAssumptionName newVariableName vn1 (vn', sort1) f'1 (AllE (proof, Var vn'))
        | _ -> proof
    let f' = moveInwardsFormula f_snf
    let ret_fun proof = 
        let newA, newV = name_funs [proof]
        moveInwardsProof newA newV f_snf proof
    f', ret_fun

type SubstitutionTree = Branch of SubstitutionTree * SubstitutionTree | Leaf of Map<VarName, Term>

let rec makeSubstitutionTree formula (maps: List<Clause * Map<VarName, Term>>) : SubstitutionTree * List<Clause * Map<VarName, Term>> =
    match dropUniQuanti formula with
    | Con (f1, f2) ->
        let subtree1, maps' = makeSubstitutionTree f1 maps
        let subtree2, maps' = makeSubstitutionTree f2 maps'
        Branch (subtree1, subtree2), maps'
    | _ -> 
        match clausify (dropUniQuanti formula) with
        | elm::[] ->
            let i = List.findIndex (fun (clause, map) -> elm = clause) maps
            Leaf (maps.[i] |> snd), List.removeAt i maps
        | _ -> failwith "There should only be one clause"

let eliminateAllQuantifiers formula (maps:  List<Clause * Map<VarName, Term>>) : (Proof -> Formula * Proof) =
    let rec helper formula map proof =
        match formula with
        | All ((vn, sort), f1) ->
            match Map.tryFind vn map with
            | Some term -> helper (substitute term vn f1) map (AllE (proof, term))
            | None -> failwith "varname was not in substitution map"
        | _ -> formula, proof
    
    let rec elimQuan newAssumptionName newVariableName formula substitution_tree proof =
        let elimQuan = elimQuan newAssumptionName newVariableName
        match formula, substitution_tree with
        | Con (f1, f2), Branch (sub_tree1, sub_tree2) ->
            let f1', p1 = elimQuan f1 sub_tree1 (ConE1 proof)
            let f2', p2 = elimQuan f2 sub_tree2 (ConE2 proof)
            Con (f1', f2'), ConI (p1, p2)
        | _, Leaf map -> helper formula map proof
        | _ -> failwithf "formula = %s, substitution_tree = %A" (ppFormula formula) substitution_tree


    let substitution_tree, _ = makeSubstitutionTree formula maps
    let name_funs proof = makeAssumptionCreatorFun proof "Assumption_MAQIW", makeVariableCreatorFun formula proof "x_MAQIW"
    let f', proof_fun = moveAllQuantifiersInWards formula
    let ret_fun proof = 
        let newA, newV = name_funs [proof]
        elimQuan newA newV f' substitution_tree (proof_fun proof)
    ret_fun

let proveFirstOrderLogicSequent antecedents succedent : Option<ProofSchema> =
    let proveConjuntionOfProofRefs (proof_refs : Map<Formula, Proof>) : Proof option = 
        let rec leftSide (proof_refs : (Formula * Proof) List) : Proof option = 
            match proof_refs with
            | [] -> None
            | (_, proof1)::rst -> 
                match leftSide rst with
                | Some proof2 -> Some (ConI (proof1, proof2))
                | None -> Some proof1
        proof_refs
        |> Map.toList
        |> leftSide

    let rec leftSide (antecedents : Formula List) : Formula option = 
        match antecedents with
        | [] -> None
        | f1::rst -> 
            match leftSide rst with
            | Some f2 -> Some (Con(f1, f2))
            | None -> Some f1

    let implication =
        match leftSide antecedents with
        | Some left_side -> Imp (left_side, succedent)
        | None -> succedent
    let neg_f_snf, clause_substitution_opt = isValid implication
    match clause_substitution_opt with
    | Some clause_substitution ->
        let neg_f_pcnf, toPCNFProof, fromPCNFProof = toPCNF (Neg implication)
        let proof_refs = List.mapi (fun i f -> f, Assumption (sprintf "A%i" i)) antecedents |> Map.ofList
        let antecedents_proof_schema = List.mapi (fun i f -> (sprintf "A%i" i), f) antecedents |> Map.ofList
        let con_proof_opt = proveConjuntionOfProofRefs proof_refs
        let proof_of_pnf =  toPCNFProof (Assumption "InitialPBC")
        let proof_of_snf = ImpE (Assumption "PcnfToSnf", proof_of_pnf)
        let f_snf_grounded, proof_of_snf_grounded = eliminateAllQuantifiers neg_f_snf clause_substitution proof_of_snf
        let proof_of_bot_opt = iterativeDeepeningWithProofClassical 1000 (Map.ofList [f_snf_grounded, proof_of_snf_grounded]) Bot
        match proof_of_bot_opt with
        | Some proof_of_bot ->
            let proof_of_imp = PBC (("InitialPBC", Neg implication), proof_of_bot)
            let proof = 
                match con_proof_opt with
                | Some proof_of_con -> 
                    ImpE (proof_of_imp, proof_of_con)
                | None -> proof_of_imp
            let formulas = clause_substitution |> List.collect (fun (_, sub_map) -> sub_map |> Map.toList |> List.map (fun (_, term) -> Eq(term, term)))
            let all_extracts = Imp (neg_f_pcnf, neg_f_snf)::f_snf_grounded::antecedents@formulas
            let map = all_extracts |> List.mapi (fun i f -> i, f) |> Map.ofList
            let signature = extractSignatureFromSequent map succedent
            let parameters_snf_imp = extractParametersFormula (Imp (neg_f_pcnf, neg_f_snf))
            let parameters_succedemt = extractParametersFormula succedent
            let parameters = extractParametersProof (Set.union parameters_succedemt parameters_snf_imp) proof
            let antecedents_proof_schema' = Map.add "PcnfToSnf" (Imp (neg_f_pcnf, neg_f_snf)) antecedents_proof_schema
            Some (signature, parameters, antecedents_proof_schema', succedent, proof)
        | None -> failwith "Inversion did not find a proof"
    | None -> None

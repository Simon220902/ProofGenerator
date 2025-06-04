module NewNameFunctions

open ProofSyntax
open ProofUtilityFunctions

let rec pickNewName taken name =
    if Set.contains name taken then pickNewName taken (name + "'")
    else name

let rec findFreeBaseName (taken_names : Set<string>) (base_name : string) : string =
    if Set.fold (fun acc (name : string) -> name.StartsWith base_name || acc) false taken_names 
    then findFreeBaseName taken_names (base_name + "'")
    else base_name

let makeNameIteratorFun (base_name : string) : (unit -> string) =
    let mutable counter = 1
    fun () -> 
        counter <- counter + 1
        sprintf "%s%i" base_name (counter - 1)

let makeAssumptionCreatorFun (proofs : Proof List) (base_name: string) : (unit -> string) =
    let assumptions = List.map getAssumptions proofs |> Set.unionMany
    findFreeBaseName assumptions base_name 
    |> makeNameIteratorFun

let makeVariableCreatorFun (f : Formula) (proofs : Proof List) (base_name: string) : (unit -> string)= 
    let active_variables = Set.union (extractParametersFormula f) (List.map extractAllVariableNames proofs |> Set.unionMany)
    findFreeBaseName active_variables base_name
    |> makeNameIteratorFun

let pickFreeAssumptionName (antecedents : Proof list) name =
  let names = List.map getAssumptions antecedents |> Set.unionMany
  pickNewName names name

module NewNameFunctions

open ProofSyntax
open ProofChecker

let rec pickNewName taken name =
    if Set.contains name taken then pickNewName taken (name + "'")
    else name
let rec extractTakenNamesP proof =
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
    | ConE2 p1 -> extractTakenNamesP p1
    | ImpE  (p1, p2)
    | NegE  (p1, p2)
        | Cut   (p1, (_,_,p2))
    | ConI  (p1, p2) -> Set.union (extractTakenNamesP p1) (extractTakenNamesP p2)
    | DisE  (p1, (_, p2), (_, p3)) -> Set.unionMany (List.map extractTakenNamesP [p1;p2;p3])
    | ExiE (_, p1, (vn, p2)) -> Set.add vn (Set.union (extractTakenNamesP p1) (extractTakenNamesP p2))
    | ExiI (_, p1, t, vn) -> Set.add vn (Set.union (extractTakenNamesP p1) (extractVariablesTerm t))
    | AllE  (p1, t) ->  Set.union (extractTakenNamesP p1) (extractVariablesTerm t)
    | AllI  ((vn1, p1), vn2) -> Set.union (Set.ofList [vn1; vn2]) (extractTakenNamesP p1) 
    | EqI   t -> extractVariablesTerm t         
    | EqE   ((_, vn), p1, p2) -> 
        Set.add vn (Set.union (extractTakenNamesP p1) (extractTakenNamesP p2))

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
    let active_variables = Set.union (extractVariables f) (List.map extractTakenNamesP proofs |> Set.unionMany)
    findFreeBaseName active_variables base_name
    |> makeNameIteratorFun
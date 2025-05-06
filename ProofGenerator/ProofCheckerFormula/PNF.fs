module PNF

open ProofSyntax
open OccursFreeIn
open Substitute

let exi (vn, f) = Exi (vn, f)
let all (vn, f) = All (vn, f)
let neg f = Neg f
let con (f1, f2) = Con (f1, f2)
let dis (f1, f2) = Dis (f1, f2)
let imp (f1, f2) = Imp (f1, f2)

let rec pickNewName taken name =
    if Set.contains name taken then pickNewName taken (name + "'")
    else name

let rec helperFun1 f vn quan wrap v_names =
    if Set.contains vn v_names then
        let free_vars = freeVars f
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f' = substitute (Var new_name) vn f
        quan (new_name, toPF v_names' (wrap f'))
    else
        quan (vn, toPF v_names (wrap f))

and helperFun2 f1 f2 vn quan wrap v_names =
    if Set.contains vn v_names || occursFreeIn vn f2 then
        let free_vars = Set.union (freeVars f1) (freeVars f2)
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f1' = substitute (Var new_name) vn f1
        quan (new_name, toPF v_names' (wrap (f1', f2)))
    else
        quan (vn, toPF v_names (wrap (f1,f2)))

and helperFun3 f1 f2 vn quan wrap v_names =
    if Set.contains vn v_names || occursFreeIn vn f1 then
        let free_vars = Set.union (freeVars f1) (freeVars f2)
        let new_name = pickNewName (Set.union free_vars v_names) vn
        let v_names' = Set.add new_name v_names
        let f2' = substitute (Var new_name) vn f2
        quan (new_name, toPF v_names' (wrap (f1, f2')))
    else
        quan (vn, toPF v_names (wrap (f1,f2)))

and toPF v_names f =
    let toPF1 = toPF v_names
    match f with
    | Neg f1 -> 
        match toPF1 f1 with
        | Exi (vn, f1') -> helperFun1 f1' vn all neg v_names
        | All (vn, f1') -> helperFun1 f1' vn exi neg v_names
        | _ -> f
    | Con (f1, f2) -> // We assume the universe is not empty (and therefore disregard the mild condition)
        match toPF1 f1, toPF1 f2 with
        | Exi (vn, f1'), f2' -> helperFun2 f1' f2' vn exi con v_names
        | All (vn, f1'), f2' -> helperFun2 f1' f2' vn all con v_names
        | f1', Exi (vn, f2') -> helperFun3 f1' f2' vn exi con v_names
        | f1', All (vn, f2') -> helperFun3 f1' f2' vn all con v_names
        | _ -> f
    | Dis (f1, f2) ->
        match toPF1 f1, toPF1 f2 with
        | Exi (vn, f1'), f2' -> helperFun2 f1' f2' vn exi dis v_names
        | f1', Exi (vn, f2') -> helperFun3 f1' f2' vn exi dis v_names
        | All (vn, f1'), f2' -> helperFun2 f1' f2' vn all dis v_names
        | f1', All (vn, f2') -> helperFun3 f1' f2' vn all dis v_names
        | _ -> f
    | Imp (f1, f2) ->
        match toPF1 f1, toPF1 f2 with
        | Exi (vn, f1'), f2' -> helperFun2 f1' f2' vn all imp v_names
        | All (vn, f1'), f2' -> helperFun2 f1' f2' vn exi imp v_names
        | f1', Exi (vn, f2') -> helperFun3 f1' f2' vn exi imp v_names
        | f1', All (vn, f2') -> helperFun3 f1' f2' vn all imp v_names
        | _ -> f
    | All (vn, f1) -> All (vn, toPF1 f1)
    | Exi (vn, f1) -> Exi (vn, toPF1 f1)
    | Top | Bot | Pred _ | Eq _ -> f
    
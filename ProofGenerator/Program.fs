open ProofChecker

// P, Q |- P /\ Q
let P = Pred ("P", [])
let Q = Pred ("Q", [])


let antecedents1 = Set.ofList [P; Q]
let succedent1 = Con (P, Q)
let proof1 =
    ConI (
        Assumption P, Assumption Q
    )
printfn "Proof1:"
check (antecedents1, succedent1, proof1)

let antecedents2 = Set.ofList [Con (P, Q)]
let succedent2 = Imp (P, Q)
let proof2 =
    ImpI (
        P, ConE2 (Assumption (Con (P, Q)))
    )
printfn "Proof2:"
check (antecedents2, succedent2, proof2)

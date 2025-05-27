module ProofMacros

open ProofSyntax
open NewNameFunctions

let MT (imp_LHS : Formula) (imp_proof : Proof) (neg_RHS_proof : Proof) : Proof =
  let MT_imp_LHS = pickFreeAssumptionName [imp_proof ; neg_RHS_proof] "MT_imp_LHS"
  NegI ((MT_imp_LHS, imp_LHS), NegE (ImpE (imp_proof, Assumption MT_imp_LHS), neg_RHS_proof))
   
let DblNegE (phi : Formula) (neg_neg_proof : Proof) =
  let DblNegE_assump = pickFreeAssumptionName [neg_neg_proof] "DblNegE_assump"
  PBC ((DblNegE_assump, Neg (phi)), NegE (Assumption DblNegE_assump, neg_neg_proof))

let LEM (phi : Formula) =
  let l3 = DisI1 (Assumption "LEM_phi_assump", Neg phi)
  let l4 = NegE (l3, Assumption "LEM_neg_LEM_assump")
  let l5 = NegI (("LEM_phi_assump", phi), l4)
  let l6 = DisI2 (phi, l5)
  let l7 = NegE (l6, Assumption "LEM_neg_LEM_assump")
  let l8 = NegI (("LEM_neg_LEM_assump", Neg (Dis (phi, Neg phi))), l7)
  DblNegE (Dis (phi, (Neg phi))) l8

let DblNegI (phi : Formula) (proof : Proof) =
  let DblNegI_assump = pickFreeAssumptionName [proof] "DblNegI_assump"
  NegI ((DblNegI_assump, Neg (phi)), NegE (proof, Assumption DblNegI_assump))

// ~(phi \/ psi) |- ~phi /\ ~psi
let DeMorgansLawNegDisForward (phi : Formula) (psi : Formula) (proof : Proof) =
  let newAssumptionName = makeAssumptionCreatorFun [proof] "DeMorgansLawNegDisForward"
  let box1_assump = newAssumptionName ()
  let box2_assump = newAssumptionName ()
  let l1 = proof
  let l2 = Assumption box1_assump
  let l3 = DisI1 (l2,  psi)
  let box1 = NegE (l3, l1)
  let l4 = NegI ((box1_assump, phi), box1)
  let l5 = Assumption box2_assump
  let l6 = DisI2 (phi, l5)
  let box2 = NegE (l6, l1)
  let l7 = NegI ((box2_assump, psi), box2)
  ConI (l4, l7)

// ~phi /\ ~psi |- ~(phi \/ psi)
let DeMorgansLawNegDisBackward (phi : Formula) (psi : Formula) (proof : Proof) =
  let newAssumptionName = makeAssumptionCreatorFun [proof] "DeMorgansLawNegDisBackward"
  let box1_assump = newAssumptionName ()
  let box2_assump = newAssumptionName ()
  let box3_assump = newAssumptionName ()
  let l1 = proof
  let l2 = Assumption box3_assump
  let l3 = Assumption box1_assump
  let l4 = ConE1 l1
  let box1 = NegE (l3, l4)
  let l5 = Assumption box2_assump
  let l6 = ConE2 l1
  let box2 = NegE (l5, l6)
  let box3 = DisE (l2, (box1_assump, box1), (box2_assump, box2))
  NegI ((box3_assump, Dis (phi, psi)), box3)

// ~(phi /\ psi) |- ~phi \/ ~psi
let DeMorgansLawNegConForward (phi : Formula) (psi : Formula) (proof : Proof) =
  let newAssumptionName = makeAssumptionCreatorFun [proof] "DeMorgansLawNegConForward"
  let box1_assump = newAssumptionName ()
  let box2_assump = newAssumptionName ()
  let box3_assump = newAssumptionName ()
  let l1 = proof
  let l2 = LEM (phi)
  let l3 = Assumption box2_assump
  let l4 = Assumption box1_assump
  let l5 = ConI (l3, l4)
  let box1 = NegE (l5, l1)
  let l6 = NegI ((box1_assump, psi), box1)
  let box2 = DisI2 (Neg phi, l6)
  let l7 = Assumption box3_assump
  let box3 = DisI1 (l7, Neg psi)
  DisE (l2, (box2_assump, box2), (box3_assump, box3))

// ~phi \/ ~psi |- ~(phi /\ psi)
let DeMorgansLawNegConBackward (phi : Formula) (psi : Formula) (proof : Proof) =
  let newAssumptionName = makeAssumptionCreatorFun [proof] "DeMorgansLawNegConBackward"
  let box1_assump = newAssumptionName ()
  let box2_assump = newAssumptionName ()
  let box3_assump = newAssumptionName ()
  let l1 = proof
  let l2 = Assumption box3_assump
  let l3 = Assumption box1_assump
  let l4 = ConE1 l2
  let box1 = NegE (l4, l3)
  let l6 = Assumption box2_assump
  let l7 = ConE2 l2
  let box2 = NegE (l7, l6)
  let box3 = DisE (l1, (box1_assump, box1), (box2_assump, box2))
  NegI ((box3_assump, Con(phi, psi)), box3)

let impBotToNeg phi phi_imp_bot_proof = // returns neg_phi
  let imp_bot_to_neg_assump = pickFreeAssumptionName [phi_imp_bot_proof] "imp_bot_to_neg_assump"
  NegI ((imp_bot_to_neg_assump, phi), ImpE (phi_imp_bot_proof, Assumption imp_bot_to_neg_assump))

let negToImpBot phi neg_phi_proof =
  let phi_assump = pickFreeAssumptionName [neg_phi_proof] "phi_assump"
  ImpI ((phi_assump, phi), NegE (Assumption phi_assump, neg_phi_proof))

let negImpToDisNeg (phi : Formula) newAssumptionName (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let box3_assump = newAssumptionName ()
    let box4_assump = newAssumptionName ()
    let box5_assump = newAssumptionName ()
    let box6_assump = newAssumptionName ()
    let box7_assump = newAssumptionName ()
    let box8_assump = newAssumptionName ()
    let f1, f2 =
        match phi with
        | Neg (Imp(f1,f2)) -> f1,f2
        | _ -> failwithf "Expecting Neg (Imp) but got %s" (ppFormula phi)
    let l1 = Assumption box1_assump
    let l2 = Assumption box2_assump
    let l3 = Assumption box3_assump
    let l4 = NegE (l3, l2)
    let l5 = BotE (l4, f2)
    let l6 = ImpI ((box3_assump, f1), l5)
    let l7 = Assumption box4_assump
    let l8 = Assumption box5_assump
    let l9 = l7
    let l10 = ImpI ((box5_assump, f1), l9)
    let l11 = DisE (l1, (box2_assump, l6), (box4_assump, l10))
    let l12 = NegE (l11, proof)
    let l13 = NegI ((box1_assump, Dis(Neg f1, f2)), l12)
    let l14 = Assumption box6_assump
    let l15 = Assumption box7_assump
    let l16 = Assumption box8_assump
    let l17 = DisI2 (Neg f1, l16)
    let l18 = NegE (l17, l13)
    let l19 = NegI ((box8_assump, f2), l18)
    let l20 = ConI (l15, l19)
    let l21 = NegE (l20, l14)
    let l22 = NegI ((box7_assump, f1), l21)
    let l23 = DisI1 (l22, f2)
    let l24 = NegE (l23, l13)
    PBC ((box6_assump, Neg (Con(f1, Neg f2))), l24)

// ~phi \/ psi |- phi => psi
let disToImp (phi : Formula) (psi : Formula) (proof : Proof) =
  let newAssumptionName = makeAssumptionCreatorFun [proof] "disToImp"
  let box1_assump = newAssumptionName ()
  let impi1_assump = newAssumptionName ()
  let box2_assump = newAssumptionName ()
  let impi2_assump = newAssumptionName ()
  let l1 = proof
  let box1 =
    let l2 = Assumption box1_assump
    let impi1 =
      let l3 = Assumption impi1_assump
      let l4 = NegE (l3, l2)
      BotE (l4, psi)
    ImpI ((impi1_assump, phi), impi1)
  let box2 =
    let l5 = Assumption box2_assump
    let l6 = Assumption impi2_assump
    ImpI ((impi2_assump, phi), l5)
  DisE (proof, (box1_assump, box1), (box2_assump, box2))

let impToDis (phi : Formula) (psi : Formula) (proof : Proof) =
  let newAssumptionName = makeAssumptionCreatorFun [proof] "impToDis"
  let box1_assump = newAssumptionName ()
  let box2_assump = newAssumptionName ()
  let l1 = proof
  let l2 = LEM phi
  let box1 =
    let l3 = Assumption box1_assump
    let l4 = ImpE (l1, l3)
    DisI2 (Neg phi, l4)
  let box2 =
    let l5 = Assumption box2_assump
    DisI1 (l5, psi)
  DisE (l2, (box1_assump, box1), (box2_assump, box2))

(*
impToDis: {phi}{psi}
    proof (phi => psi , |- ~ phi \/ psi) =
[phi][psi]
phi => psi              assumption; [l1]
phi \/ ~ phi            by lem ; [l2]
(
    phi                 assumption; [l3]
    psi                 by imp_e l3 l1 ; [l4]
    ~ phi \/ psi        by dis_i2 l4
) ; [box1]
(
    ~ phi               assumption; [l5]
    ~ phi \/ psi        by dis_i1 l5
) ; [box2]
~ phi \/ psi            by dis_e l2 box1 box2.
*)
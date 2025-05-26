module PNFMacros

open ProofSyntax
open Substitute
    
let negAll (v_name, f1) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Assumption box1_assump
    let l3 = Assumption box2_assump
    let l4 = ExiI (Neg f1, l3, Var v_name', v_name)
    let l5 = NegE (l4, l2)
    let f1' = substitute (Var v_name') v_name f1
    let l6 = NegI ((box2_assump, Neg f1'), l5)
    let l7 = DblNegE f1' l6
    let l8 = AllI ((v_name', l7), v_name)
    let l9 = NegE (l8, l1)
    PBC ((box1_assump, Neg (Exi (v_name, Neg f1))), l9)

let negExi (v_name, f1) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let l1 = proof
    let l3 = Assumption box1_assump
    let l4 = ExiI (f1, l3, Var v_name', v_name)
    let l5 = NegE (l4, l1)
    let f1' = substitute (Var v_name') v_name f1
    let l6 = NegI ((box1_assump, f1'), l5)
    AllI ((v_name', l6), v_name)

let conAllLeft (v_name : VarName) (v_name': VarName) (proof : Proof) =
    let l1 = proof
    let l2 = ConE1 l1
    let l3 = ConE2 l1
    //Var x'
    let l5 = AllE (l2, Var v_name')
    let l6 = ConI (l5, l3)
    AllI ((v_name', l6), v_name)

let conExiLeft (v_name, f1, f2) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let l1 = proof
    let l2 = ConE1 l1
    let l3 = ConE2 l1
    // Var v_name'
    let l5 = Assumption box1_assump
    let l6 = ConI (l5, l3)
    let l7 = ExiI (Con (f1, f2), l6, Var v_name', v_name)
    ExiE (box1_assump, l2, (v_name', l7))

let conAllRight v_name (v_name': VarName) (proof : Proof) =
    let l1 = proof
    let l2 = ConE1 l1
    let l3 = ConE2 l1
    //Var x'
    let l5 = AllE (l3, Var v_name')
    let l6 = ConI (l2, l5)
    AllI ((v_name', l6), v_name)

let conExiRight (v_name, f1, f2) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let l1 = proof
    let l2 = ConE1 l1
    let l3 = ConE2 l1
    // Var v_name'
    let l5 = Assumption box1_assump
    let l6 = ConI (l2, l5)
    let l7 = ExiI (Con (f1, f2), l6, Var v_name', v_name)
    ExiE (box1_assump, l3, (v_name', l7))

let disAllLeft (v_name, f1, f2) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Assumption box1_assump
    // Var x'
    let l4 = AllE (l2, Var v_name')
    let l5 = DisI1 (l4, f2)
    let l6 = AllI ((v_name', l5), v_name)
    let l7 = Assumption box2_assump
    // Var x'
    let f1_sub = substitute (Var v_name') v_name f1
    let l9 = DisI2 (f1_sub, l7)
    let l10 = AllI ((v_name', l9), v_name)
    DisE (l1, (box1_assump, l6), (box2_assump, l10))

let disExiLeft (v_name, f1, f2) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let box3_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Assumption box1_assump
    // Var x'
    let l4 = Assumption box2_assump
    let l5 = DisI1 (l4, f2)
    let l6 = ExiI (Dis(f1, f2), l5, Var v_name', v_name)
    let l7 = ExiE (box2_assump, l2, (v_name', l6))
    let l8 = Assumption box3_assump
    let l9 = DisI2 (f1, l8)
    let l10 = ExiI (Dis(f1, f2), l9, Var v_name, v_name)
    DisE (l1, (box1_assump, l7), (box3_assump, l10))

let disAllRight (v_name, f1, f2) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Assumption box1_assump
    // Var x'
    let f2_sub = substitute (Var v_name') v_name f2
    let l4 = DisI1 (l2, f2_sub)
    let l5 = AllI ((v_name', l4), v_name)
    let l6 = Assumption box2_assump
    // Var x'
    let l8 = AllE (l6, Var v_name')
    let l9 = DisI2 (f1, l8)
    let l10 = AllI ((v_name', l9), v_name)
    DisE (l1, (box1_assump, l5), (box2_assump, l10))

let disExiRight (v_name, f1, f2) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let box3_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Assumption box1_assump
    let l3 = DisI1 (l2, f2)
    let l4 = ExiI (Dis(f1, f2), l3, Var v_name, v_name)
    let l5 = Assumption box2_assump
    // Var x'
    let l7 = Assumption box3_assump
    let l8 = DisI2 (f1, l7)
    let l9 = ExiI (Dis(f1, f2), l8, Var v_name', v_name)
    let l10 = ExiE (box3_assump, l5, (v_name', l9))
    DisE (l1, (box1_assump, l4), (box2_assump, l10))

let negImpToDisNeg (f1, f2) newAssumptionName (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let box3_assump = newAssumptionName ()
    let box4_assump = newAssumptionName ()
    let box5_assump = newAssumptionName ()
    let box6_assump = newAssumptionName ()
    let box7_assump = newAssumptionName ()
    let box8_assump = newAssumptionName ()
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

let impAllLeft (v_name, f1, f2) newAssumptionName (v_name': VarName) (v_name'': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    
    let l1 = proof
    let l2 = Assumption box1_assump
    let l3 = Var "x'"
    let l4 = Assumption box2_assump
    let l5 = ExiI (Imp (f1, f2), l4, Var v_name', v_name)
    let l6 = NegE (l5, l2)
    let f1' = substitute (Var v_name') v_name f1
    let l7 = NegI ((box2_assump, Imp (f1' ,f2)), l6)
    let l32 = negImpToDisNeg (f1', f2) newAssumptionName l7
    let l33 = AllI ((v_name', l32), v_name)
    let l34 = AllE (l33, Var v_name)
    let l35 = ConE2 l34
    let l36 = Var "x'" 
    let l37 = AllE (l33, Var v_name'')
    let l38 = ConE1 l37
    let l39 = AllI ((v_name'', l38), v_name)
    let l40 = ImpE (l1, l39)
    let l41 = NegE (l40, l35)
    PBC ((box1_assump, Neg (Exi (v_name, Imp (f1, f2)))), l41)

let impExiLeft (v_name, f1) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Var "x'"
    let l3 = Assumption box1_assump
    let f1' = substitute (Var v_name') v_name f1
    let l4 = ExiI (f1, l3, Var v_name', v_name)
    let l5 = ImpE (l1, l4)
    let l6 = ImpI ((box1_assump, f1'), l5)
    AllI ((v_name', l6), v_name)

let impAllRight (v_name, f1) newAssumptionName (v_name': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Var "x'"
    let l3 = Assumption box1_assump
    let l4 = ImpE (l1, l3)
    let l5 = AllE (l4, Var v_name')
    let l6 = ImpI ((box1_assump, f1), l5)
    AllI ((v_name', l6), v_name)

let impExiRight (v_name, f1, f2) newAssumptionName (v_name': VarName) (v_name'': VarName) (proof : Proof) =
    let box1_assump = newAssumptionName ()
    let box2_assump = newAssumptionName ()
    let box3_assump = newAssumptionName ()
    let l1 = proof
    let l2 = Assumption box1_assump
    let l3 = Var "x'"
    let l4 = Assumption box2_assump
    let l5 = ExiI (Imp (f1, f2), l4, Var v_name', v_name)
    let l6 = NegE (l5, l2)
    let f2' = substitute (Var v_name') v_name f2
    let l7 = NegI ((box2_assump, Imp (f1, f2')), l6)
    let l32 = negImpToDisNeg (f1, f2') newAssumptionName l7
    let l33 = AllI ((v_name', l32), v_name)
    let l34 = AllE (l33, Var v_name)
    let l35 = ConE1 l34
    let l36 = ImpE (l1, l35) 
    let l37 = Var "x'" 
    let l38 = Assumption box3_assump
    let l39 = AllE (l33, Var v_name'')
    let l40 = ConE2 l39
    let l41 = NegE (l38, l40)
    let l42 = ExiE (box3_assump, l36, (v_name'', l41))
    PBC ((box1_assump, Neg (Exi (v_name, Imp (f1, f2)))), l42)
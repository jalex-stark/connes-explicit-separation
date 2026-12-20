import Connes.LowerBd.Bits

/-! Lower bounds for perfect separations. Check the statements and their axiom dependencies. -/

open MIPStar

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB) :=
  LowerBd.three_needs_four C hc hq

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY) :=
  LowerBd.binary_needs_six C hc hq

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 2) : 4 ≤ C.nX ∧ 6 ≤ C.nY :=
  LowerBd.three_two_six C hc hq ha hb

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 3) : 4 ≤ C.nX ∧ 4 ≤ C.nY :=
  LowerBd.small_answers_questions C hc hq ha hb

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    144 ≤ C.nX * C.nY * C.nA * C.nB :=
  LowerBd.total_size C hc hq

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    Real.logb 2 144 ≤ Real.logb 2 C.nX + Real.logb 2 C.nY +
      Real.logb 2 C.nA + Real.logb 2 C.nB :=
  LowerBd.total_bits C hc hq

example (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    8 ≤ Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB :=
  LowerBd.fixed_bits C hc hq

#check @MIPStar.LowerBd.three_needs_four
#check @MIPStar.LowerBd.binary_needs_six
#check @MIPStar.LowerBd.three_two_six
#check @MIPStar.LowerBd.small_answers_questions
#check @MIPStar.LowerBd.total_size
#check @MIPStar.LowerBd.total_bits
#check @MIPStar.LowerBd.fixed_bits

#print axioms MIPStar.LowerBd.three_needs_four
#print axioms MIPStar.LowerBd.binary_needs_six
#print axioms MIPStar.LowerBd.three_two_six
#print axioms MIPStar.LowerBd.small_answers_questions
#print axioms MIPStar.LowerBd.total_size
#print axioms MIPStar.LowerBd.total_bits
#print axioms MIPStar.LowerBd.fixed_bits

import Connes.GapFormal.Questions

/-! The 31-bit game with independent uniform questions. -/
open MIPStar

example : ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧
    (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧ C.qValue ≤ 495/1000 :=
  GapFormal.questions31

set_option pp.fullNames true in
#check @MIPStar.GapFormal.questions31
#print axioms MIPStar.GapFormal.questions31

example : ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧
    C.coValue = 1 ∧ C.qValue ≤ 495/1000 ∧
    C.nA ≤ 2^(2^10393-1) ∧ C.nB ≤ 2^(2^10393-1) :=
  GapFormal.questions31_answers

set_option pp.fullNames true
#check @MIPStar.GapFormal.questions31Game
#check @MIPStar.GapFormal.questions31Game_spec
#check @MIPStar.GapFormal.questions31AnswerBits_range
#check @MIPStar.GapFormal.questions31_answers
#print axioms MIPStar.GapFormal.questions31Game
#print axioms MIPStar.GapFormal.questions31Game_spec
#print axioms MIPStar.GapFormal.questions31AnswerBits_range
#print axioms MIPStar.GapFormal.questions31_answers

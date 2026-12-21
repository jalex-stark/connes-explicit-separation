import Connes.PinScore.Cells

/-! The six remaining tests recover the local calibration cost. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (p : Sheet l w)

noncomputable def disagrees (x : Slot l w) (a : Bit) : ℝ :=
  p x x a (opp a) + p x x (opp a) a

theorem same (x : Slot l w) (a : Bit) :
    debit s p (x,x) = disagrees p x a := by
  fin_cases a <;> simp [debit,reject,test_self,disagrees,Bit,Fin.sum_univ_two,opp,add_comm]

theorem key (i : Fin l) (x : Fin w) (a : Bit) (h : sign s i x = a) :
    debit s p (.inl x,row i) = p (.inl x) (row i) (opp a) 0 ∧
    debit s p (row i,.inl x) = p (row i) (.inl x) 0 (opp a) := by
  fin_cases a <;> simp [debit,reject,row,test,h,Bit,Fin.sum_univ_two,opp]

variable (hs : Ready s)
include hs

#print axioms same
#print axioms key
end MIPStar.Connes.PinScore

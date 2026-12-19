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

noncomputable def otherChecks (d : Draw l w) : ℝ :=
  let k := (s d.1).key
  let x := yes k
  let y := yes d.2
  let u := row d.1
  p u (row (d.1+1)) 1 0 + p u (row (d.1+1)) 1 1 +
    3 * p x u (opp k.2) 0 + 6 * p u x 0 (opp k.2) +
    7 * p u y 0 (opp d.2.2) +
    7 * disagrees p x k.2 + 4 * disagrees p u 0

noncomputable def charge (d : Draw l w) : ℝ := hit p (label s d) + otherChecks s p d

theorem same (x : Slot l w) (a : Bit) :
    debit s p (x,x) = disagrees p x a := by
  fin_cases a <;> simp [debit,reject,test_self,disagrees,Bit,Fin.sum_univ_two,opp,add_comm]

theorem key (i : Fin l) (x : Fin w) (a : Bit) (h : sign s i x = a) :
    debit s p (.inl x,row i) = p (.inl x) (row i) (opp a) 0 ∧
    debit s p (row i,.inl x) = p (row i) (.inl x) 0 (opp a) := by
  fin_cases a <;> simp [debit,reject,row,test,h,Bit,Fin.sum_univ_two,opp]

variable (hs : Ready s)
include hs

theorem unary (i : Fin l) : debit s p (row i,row (i+1)) =
    p (row i) (row (i+1)) 1 0 + p (row i) (row (i+1)) 1 1 := by
  obtain ⟨h,h'⟩ := hs.cycle i
  simp [debit,reject,row,test,h,h',Bit,Fin.sum_univ_two]

theorem sum_pack (d : Draw l w) (h : d ∈ draws s) :
    ((pack s d).map (debit s p)).sum = otherChecks s p d := by
  have hk := key s p d.1 (s d.1).key.1 (s d.1).key.2 (by simp [sign])
  have ht := (key s p d.1 d.2.1 d.2.2 (hs.read _ _ ((mem_draws s d).mp h))).2
  simp only [pack,List.map_append,List.map_cons,List.map_nil,List.map_replicate,
    List.sum_append,List.sum_replicate,List.sum_cons,List.sum_nil,add_zero,nsmul_eq_mul]
  rw [unary s p hs,same s p (yes (s d.1).key) (s d.1).key.2,same s p (row d.1) 0]
  unfold otherChecks yes
  rw [hk.1,hk.2,ht]
  norm_num

#print axioms same
#print axioms key
#print axioms unary
#print axioms sum_pack
end MIPStar.Connes.PinScore

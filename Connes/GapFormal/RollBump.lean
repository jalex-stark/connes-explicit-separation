import Connes.GapFormal.RollCover

/-! costtranscript.tex. The excess root probability is paid once per label. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

namespace Rules
variable (s : Rules F G) (g : G)

variable (z : Wide.V F) (a : Chain F)

/-- Bound each incoming charge by the common rate and the possible excess (sec:sums). -/
lemma due_le (j : Step) :
    s.due j z g a ≤ 69/262144*s.track z g a+1771/262144*s.bump j z g a := by
  have n := s.track_nn g z a
  have m : 0 ≤ s.bump j z g a := by
    unfold bump
    split
    · exact tag_nn _
    · exact le_rfl
  unfold due
  by_cases k : s.ask g j z (triple j a).1
  · rw [tag,if_pos k,mul_one,rate,chi]
    have h := s.stop_track g z a (s.cover g z a j k)
    split
    next i =>
      have f : s.high g := by simp [high,k.1,show 0 < s.start g by omega]
      rw [bump,if_pos i,flagged,tag,if_pos f]
      linarith only [h]
    linarith only [h,m]
  rw [tag,if_neg k,mul_zero]
  positivity

/-- Count the excess rate at most once across all stages (sec:sums). -/
theorem paid :
    ∑ j, s.due j z g a ≤ 10557/262144*s.track z g a+1771/262144*s.flagged z g a := by
  have h := sum_le_sum (s:=univ) fun j _ => s.due_le g z a j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
  refine h.trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (s.one_bump g z a) (by norm_num)))
  norm_num
  ring

#print axioms paid
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage

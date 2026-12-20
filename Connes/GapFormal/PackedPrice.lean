import Connes.GapFormal.Tuned

/-! Dinur/paper/costpacked.tex eq:packedprice, costcoherent.tex
eq:shortprefix and costdirect.tex eq:Efull. Retain the joint
collision and root factor throughout. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

namespace W

/-- Off-diagonal multiplier after absorbing the hash collision probability (eq:packedprice). -/
def off := √(2/(1-collision))
/-- Joint root and hash displacement price at one prefix (eq:packedprice). -/
def packed := √rootError*(√2+√(collision*rootError)*off)+
  off*√(rootError+2*√(collision*rootError))

/-- The combined packed displacement fits the rational prefix allowance (eq:packedprice). -/
theorem packed_le : packed ≤ prefixFee := by
  have h : √rootError ≤ 913490573/62500000000 := by
    apply sqrt_le_iff.mpr
    norm_num [rootError]
  have h₁ : off ≤ 283396763373/200000000000 := by
    apply sqrt_le_iff.mpr
    norm_num [collision]
  have h₂ : √(collision*rootError) ≤ 913490573/1000000000000 := by
    apply sqrt_le_iff.mpr
    norm_num [collision,rootError]
  have h₃ : √(rootError+2*√(collision*rootError)) ≤ 9034609439/200000000000 := by
    refine (sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2)) rootError)).trans ?_
    apply sqrt_le_iff.mpr
    norm_num [rootError]
  have ho : 0 ≤ off := sqrt_nonneg _
  unfold packed
  apply le_trans (b:=913490573/62500000000*
    (14142135623731/10000000000000+913490573/1000000000000*(283396763373/200000000000))+
    283396763373/200000000000*(9034609439/200000000000))
  · gcongr
    exact rootTwo
  · norm_num [prefixFee]

/-- Eighteen root contributions fit the feedback coefficient (eq:packedprice). -/
lemma feedback_bound : √18*√rootError ≤ feedback := by
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 18),sqrt_le_iff]
  exact ⟨shares.2.2.1,shares.2.2.2⟩

end W

variable {t : Tariff} {f : Fees t} (g : Tuning f)
include g

/-- Convert one RMS bound on the uniform stage to the correction root on the full prompts. No
independence between the stages is used (eq:packedprice). -/
theorem Tuning.corrections {x R : ℝ} (hr : 0 ≤ R) :
    √18*(√(f.TK*x)+W.packed*√(f.TK*x)+
      √(1256/1000*W.rootError*x)+√W.rootError*R) ≤
      √(t.TC*x)+W.feedback*R := by
  have hc := t.pos.2.2.2.2.2.2.1
  have ht := (f.short.funds.pos.trans f.short.funds.cost).le
  have he := mul_le_mul_of_nonneg_right W.packed_le (sqrt_nonneg (f.TK*x))
  have h₁ := mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right he (√(f.TK*x))) (√(1256/1000*W.rootError*x)))
    (sqrt_nonneg 18)
  have h₂ := mul_le_mul_of_nonneg_right W.feedback_bound hr
  have h₃ := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le
    (show (√18*(√f.TK+W.prefixFee*√f.TK+√(1256/1000*W.rootError)))^2 ≤ t.TC by
      rw [mul_pow,sq_sqrt (by norm_num)]
      exact g.prefixPrice)) (sqrt_nonneg x)
  have hd : 0 ≤ 1256/1000*W.rootError := by norm_num [W.rootError]
  rw [mul_add,← mul_assoc _ _ R]
  apply add_le_add _ h₂
  refine h₁.trans ?_
  rw [sqrt_mul ht,sqrt_mul hd,sqrt_mul hc]
  exact le_trans (le_of_eq (by ring)) h₃

#print axioms W.packed_le
#print axioms Tuning.corrections
end MIPStar.GapFormal.ScalePrice

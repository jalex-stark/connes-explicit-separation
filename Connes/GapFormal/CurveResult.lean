import Connes.GapFormal.CurveStep

/-! costfirst.tex. Last iterate and the exponential cutoff. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.RateCert
open Connes.Dinur
set_option maxHeartbeats 3200000
set_option maxRecDepth 80000

/-- Final integer for N = 65536, including the constant tail (sec:intermediate). -/
theorem iterate {X d : ℕ → ℝ} (h : Rate.Bounds 2048 217 65536 X d)
    (m : Monotone X) (start : (Block.M:ℝ) ≤ X 1) :
    (341546361752:ℝ)/100 ≤ X 65536 := by
  have v := GapFormal.RateCert.bound h m start 33200 12000476 3415463617520
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at v
  linarith only [v]

open Real Finset

/-- The reported strict gap, via a rational lower sum for the exponential (sec:intermediate). -/
theorem cutoff : exp (-(1/14500 * (341546361752/100) / 1000000)) <
    1-20986/100000 := by
  have h := sum_le_exp_of_nonneg (x:=1/14500 * (341546361752/100) / 1000000)
    (by norm_num) 8
  norm_num [sum_range_succ,Nat.factorial] at h
  rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
  norm_num
  linarith only [h]

end MIPStar.GapFormal.ScalePrice.First.RateCert

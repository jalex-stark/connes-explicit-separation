import Connes.GapFormal.CurveC

/-! costfirst.tex. Last iterate and the exponential cutoff. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.RateCert
open Connes.Dinur
set_option maxHeartbeats 900000

/-- Final integer for N = 65536, including the constant tail (sec:intermediate). -/
theorem iterate {X d : ℕ → ℝ} (h : Rate.Bounds 2048 217 65536 X d)
    (m : Monotone X) (start : (Block.M:ℝ) ≤ X 1) :
    (341546361752:ℝ)/100 ≤ X 65536 := by
  have s : Span 1 100000000 33302 341546361752 :=
    Span.trans chunk0 (Span.trans chunk1 (Span.trans chunk2
      (Span.trans chunk3 (Span.trans chunk4 (Span.trans chunk5
      (Span.trans chunk6 (Span.trans chunk7 (Span.trans chunk8
      (Span.trans chunk9 (Span.trans chunk10 chunk11))))))))))
  have u : (↑(100000000:ℕ):ℝ) ≤ 100 * X 1 := by
    norm_num [Block.M] at start ⊢
    linarith only [start]
  have v := s (large h) (fun i j hij => mul_le_mul_of_nonneg_left (m hij) (by norm_num)) u
  norm_num only [Nat.cast_ofNat] at v
  linarith only [v,m (by decide : 33302 ≤ 65536)]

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

#print axioms iterate
#print axioms cutoff
end MIPStar.GapFormal.ScalePrice.First.RateCert

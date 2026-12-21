import Connes.Weighted.Endpoints
import Connes.Weighted.Price
import Connes.CrownHeat
import Connes.Weighted.Dyadic
import Connes.FiveSharp.WeightedNear
import Connes.ShearSharp.Clip

/-! A pointwise weak gap for the six shears. The only relation tests
needed at X compare the two endpoint unitaries of each stored walk
after right multiplication by X. -/

namespace MIPStar.Connes.Weighted

open AltPort RootSOS ShearSharp Crown FiveSharp
open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator

variable {d : ℕ} {X : CMatrix d} {e : ℝ}

theorem step_eq (X : CMatrix d) (x : UnitaryMatrix d) :
    step X x = hsNorm (X - act x X) := by
  change Real.sqrt (q (X - act x X)) = _
  rw [← Crown.hs_sq, Real.sqrt_sq (hsNorm_nonneg _)]

theorem clip_at {x y : UnitaryMatrix d} (hx : IsSelfAdjoint X)
    (h : WeightedNear X e x y) {R : ℝ} (hR : 0 ≤ R) :
    |clip X R x - clip X R y| ≤ 2 * R * e := by
  have t : |step X x - step X y| ≤ 2 * e := by
    rw [step_eq, step_eq]
    have ht := (weighted_conjugate x y hx).trans
      (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    have hl := triangle X (act x X) (act y X)
    have hr := triangle X (act y X) (act x X)
    rw [hsNorm_sub_comm (act y X) (act x X)] at hr
    exact abs_le.mpr ⟨by linarith only [ht, hl], by linarith only [ht, hr]⟩
  rw [clip, clip, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (clip_bound hR (step_nonneg _ _) (step_nonneg _ _)).trans
    ((mul_le_mul_of_nonneg_left t hR).trans_eq (by ring))

end MIPStar.Connes.Weighted

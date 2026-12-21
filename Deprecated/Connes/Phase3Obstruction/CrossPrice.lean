import Connes.Phase3Obstruction.CrossPrice
import Deprecated.Connes.Phase3Obstruction.AngleMean

/-! Declarations formerly in `Connes.Phase3Obstruction.CrossPrice` that no main theorem uses. -/

/-!
Control the nonconstant central part from SkewFlat by a positive
linear price at the tested matrix. Only the difference of the two
central exponents contributes.
-/
namespace MIPStar.Connes.Phase3Obstruction.Central
open AltPort Crown Crown.Grid Weighted FiveSharp ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 700000
variable {d : ℕ} {X : CMatrix d}

theorem drift (x : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    disp x X ^ 2 ≤ 4 * price x 1 X := by
  have p : WeightedNear X (hsNorm ((x.val-(1:UnitaryMatrix d).val)*X)) x 1 := le_rfl
  have t := pair_action hp.isSelfAdjoint p
  have h : act (1 : UnitaryMatrix d) X = X := by
    change (1:CMatrix d)*X*star (1:CMatrix d) = X
    simp
  rw [h] at t
  exact (pow_le_pow_left₀ (disp_pos _ _) t 2).trans (by
    linarith only [sq_le_price x 1 hp hu])

theorem crossPrice (x y : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    (dot3 (metric d)).dot (Skew.off x y X) (Skew.off x y X) ≤
      1296 * price (ck x y) 1 X := by
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  rw [metric_self]
  have w (z p : F) : hsNorm (lift19 x y X i p k - lift19 x y X i p z) ≤
      18 * disp (ck x y) X := by
    rw [lift19,lift19,section19,section19,act_mul,act_mul (x^i.val * y^p.val) _ _,
      ←map_sub,act_norm]
    exact digitDist _ _ k z
  have h : hsNorm (Skew.off x y X i j k) ≤ 18 * disp (ck x y) X :=
    Skew.mean_delta (lift19 x y X i) k w
  exact (pow_le_pow_left₀ (hsNorm_nonneg _) h 2).trans (by
    linarith only [drift (ck x y) hp hu])

end
end MIPStar.Connes.Phase3Obstruction.Central

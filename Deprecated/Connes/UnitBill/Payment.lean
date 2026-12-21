import Connes.UnitBill.Payment
import Deprecated.Connes.UnitBill.Double

/-! Declarations formerly in `Connes.UnitBill.Payment` that no main theorem uses. -/

/-! Test both penalties against the true subpartition of softly
truncated weights. The common penalty costs its trace only once. -/
namespace MIPStar.Connes.UnitBill
open AltPort
open Refine (Channel cap)
open Occupied (W W_pos W_le)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β s w v R : ℝ}
variable {B : CMatrix d} {D Q Z : Fin n → CMatrix d}

variable (c : Channel U β)

theorem twice (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ B) (hr : (normalizedTrace B).re ≤ R)
    (hq : ∀ i, w • (1-Q i) ≤ c.symm (1-matrixSpectralCut (D i) (s^2))+B)
    (hv : ∑ i, c.variance (cap (CFC.sqrt (D i)) (s/2)) ≤ v) :
    w * ∑ i, (normalizedTrace (W (D i) s * (1-c.symm (Q i)))).re ≤ 4*v+R := by
  have he (i : Fin n) :
      w • (1-c.symm (Q i)) ≤ c.symm (c.symm (1-matrixSpectralCut (D i) (s^2)))+c.symm B := by
    have h := c.symm_mono (hq i)
    rwa [←Complex.coe_smul,map_smul,Complex.coe_smul,map_sub,c.symm_one,map_add] at h
  apply payment hd hu hs (c.symm_pos hb) ((congrArg Complex.re (c.symm_trace B)).le.trans hr) he
  refine (Finset.sum_le_sum fun i _ => second_weighted c (hd i) hs).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end
end MIPStar.Connes.UnitBill

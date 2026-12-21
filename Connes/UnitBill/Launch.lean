import Connes.UnitBill.Payment

/-! The test propagates through the high cut of the first smoothed
family, with the inverse distance to the endpoint as its only loss. -/
namespace MIPStar.Connes.UnitBill
open AltPort
open Refine (Channel cap)
open Occupied (W W_pos)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β s w v R m q t : ℝ}
variable {B : CMatrix d} {D Q P : Fin n → CMatrix d} (c : Channel U β)

theorem immediate (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ B) (hr : (normalizedTrace B).re ≤ R)
    (hq : ∀ i, w • (1-Q i) ≤ c.symm (1-matrixSpectralCut (D i) (s^2))+B)
    (hv : ∑ i, c.variance (cap (CFC.sqrt (D i)) (s/2)) ≤ v)
    (hw : 0 < w) (hc : 2*v+R ≤ w*q) :
    ∑ i, (normalizedTrace (W (D i) s * (1-Q i))).re ≤ q :=
  le_of_mul_le_mul_left ((single c hd hu hs hb hr hq hv).trans hc) hw

end
end MIPStar.Connes.UnitBill

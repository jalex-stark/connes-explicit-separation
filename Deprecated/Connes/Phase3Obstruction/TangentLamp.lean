import Connes.Phase3Obstruction.TangentLamp
import Deprecated.Connes.Phase3Obstruction.JoinInput

/-! Declarations formerly in `Connes.Phase3Obstruction.TangentLamp` that no main theorem uses. -/

/-! Specialize the weighted two-step estimate to the lamp channel. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent.Lamp
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 480000
set_option maxRecDepth 12000
variable {d n h m : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
    {X : CMatrix d} {a q : ℝ}

theorem payMultiple (hn : n = 50000) (hm : m ≤ 165) (J : Charge d)
    (hJ : ∀ {X}, 0 ≤ X → 0 ≤ J X)
    (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a) (hp : 0 ≤ X) (hu : X ≤ 1)
    (h : ∀ {Y}, 0 ≤ Y → Y ≤ 1 → Sharp.Gap U (303*Real.sqrt (J Y)) Y)
    {c : ℝ} (hc : 1 ≤ c)
    (hf : ∑ i : Fin (n+1), evaluate J (heat U i.val X) ≤ (c*budget m a)^2) :
    Pace U n (c*budget m a) X := by
  rw [show c * budget m a = budget m (c*a) by exact mul_left_comm _ _ _] at hf ⊢
  exact payPace hn hm J hJ (mul_nonneg (by linarith) ha)
    (hx.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha hc) (by norm_num))) hp hu h hf

end MIPStar.Connes.Phase3Obstruction.Tangent.Lamp

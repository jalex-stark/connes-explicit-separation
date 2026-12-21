import Connes.Phase3Gap.Pilot
import Deprecated.Connes.Phase3Obstruction.LedgerResult

/-! Declarations formerly in `Connes.Phase3Gap.Pilot` that no main theorem uses. -/

/-! Preserve the prices used specifically in the three shear terms,
and distinguish the bases that are fixed across the three sheets
from the one base that changes sheet. -/
namespace MIPStar.Connes.Phase3Gap.Pilot
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest Point
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
variable {d k : ℕ} {Z : Rect d k} {B : Base d} {D : CMatrix d}
    {η ε s x y : ℝ}

theorem Swing.pay {R S : ℕ → U d → U d → Prop} (v : Swing B R)
    (h : ∀ {i f g}, R i f g → S i f g) : Swing B S :=
  ⟨h v.cycle,h v.tp,h v.up,h v.qp⟩

theorem compare [NeZero d] {a b : U d} {i j : ℕ} {t : ℂ}
    (q : Bound Z η (i*j) a b) (w : ‖t‖ * ((j:ℝ)*η) ≤ ε) :
    WeightedNear (weight (t • Z)) ((i:ℝ)*ε) a b := by
  rw [WeightedNear, weight_test, Matrix.sub_mul]
  apply ((show AtVec Z (↑(i*j)*η) a b from q).scale t).mono
  rw [Nat.cast_mul]
  convert mul_le_mul_of_nonneg_left w (Nat.cast_nonneg i) using 1 <;> ring

#print axioms compare
end
end MIPStar.Connes.Phase3Gap.Pilot

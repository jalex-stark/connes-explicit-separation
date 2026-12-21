import Connes.Phase3Obstruction.Arcs
import Connes.Phase3Obstruction.Fund

/-! Evaluate the three kinds of charge on a transported weight.
Average the cost over the central digit before averaging over the power.
The negative shift is a permutation of the positive one. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid FiveSharp Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d}

def Rate (D X : CMatrix d) (L : ℝ) : Prop :=
  ∀ {u v : UnitaryMatrix d} {e : ℝ}, WeightedNear D e u v → price u v X ≤ 2*e^2 + 8*L

theorem standardRate {T : Chan d} (h : Mixed T) (hd : IsSelfAdjoint D)
    (hl : pot D (T D) ≤ L) : Rate D (T (D^2)) L := by
  intro x y e w
  apply (h.price_le hd _ _).trans
  rw [price_sq _ _ hd]
  linarith only [hl,pow_le_pow_left₀ (hsNorm_nonneg _) w 2]

end
end MIPStar.Connes.Phase3Obstruction

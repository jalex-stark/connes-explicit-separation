import Connes.Accel.SharpCharge
import Connes.Accel.Cost
import Connes.Weighted.Weight
import Connes.Weighted.Phase
import Connes.Accel.Base
import Connes.Weighted.Itinerary
import Connes.Weighted.Propagate
import Connes.Weighted.Advance
import Connes.Weighted.AdaptiveCorner

/-! Strong weighted extraction with the sharper initial charge. -/
namespace MIPStar.Connes.Accel

open AltPort Crown Weighted Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d k m : ℕ} [NeZero d]

theorem raw_of_weight (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    Raw (first u) (weight T) (2*θ) := by
  have hx (i : Fin 27) : disp (u i) (weight T) ≤ 2*θ :=
    (weight_move _ _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))
  have hz (i : Fin 41) : WeightedNear (weight T) θ (Crown.read u (words i))
      (target (-1) i) :=
    (weight_test _ (Cut.residual u i)).le.trans (hw i)
  apply decode _ hx
  rw [show (6:ℝ)*(2*θ) = 12*θ by ring]
  exact ⟨fun i => (hx i).trans (by linarith only [hθ]), read_rows (weight_self T) hx hz⟩

end MIPStar.Connes.Accel

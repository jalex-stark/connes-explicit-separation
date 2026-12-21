import Connes.BroadClip.Leak

/-! Declarations formerly in `Connes.BroadClip.Leak` that no main theorem uses. -/

/-!
# Transport a quadratic test through the adjoint

The Kadison remainder and the squared change of the test cancel
inside their sum. The trace of that sum is twice the pairing cost.
This permits several cuts at moderate thresholds without losing
control of the final requirement on support.
-/
namespace MIPStar.Connes.BroadClip
open AltPort Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β K : ℝ}
  {c : Channel U β} {X R S : CMatrix d}

theorem leak_pos (hr : 0 ≤ R) (hx : 0 ≤ X) : 0 ≤ leak R X := by
  have hh := hr.isSelfAdjoint.sq_nonneg
  rw [sq] at hh
  exact (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hh hx)).1

end
end MIPStar.Connes.BroadClip

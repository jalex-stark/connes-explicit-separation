import Connes.CrownTuned
import Connes.Block.Main

/-! FINITE2 §8. The two near invariant algebras need not be nested. First
edit the inverse generators to commute with the second one exactly. -/
namespace MIPStar.Connes.Crown

open AltPort ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h : ℕ} {U : Fin h → UnitaryMatrix d}
  {A D : StarSubalgebra ℂ (CMatrix d)} {B : Base d} {X : CMatrix d} {s : ℝ}

theorem hs_le_iff : hsNorm X ≤ s ↔ q X ≤ s^2 ∧ 0 ≤ s := by
  rw [← hs_sq]
  exact ⟨fun h => ⟨pow_le_pow_left₀ (hsNorm_nonneg _) h _, (hsNorm_nonneg _).trans h⟩,
    fun h => (sq_le_sq₀ (hsNorm_nonneg _) h.2).mp h.1⟩

theorem sq_comm (x : UnitaryMatrix d) (Y : CMatrix d) :
    q (bracket x.val Y) = disp x Y ^ 2 := by rw [disp_eq, hs_sq, bracket]

end
end MIPStar.Connes.Crown

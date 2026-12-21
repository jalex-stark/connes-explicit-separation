import Connes.Move.Algebra
import Connes.Move.Energy
import GaoYuZhi.Interface

/-! FINITE2.md §7. The two regularity inequalities follow by compression and
energy estimates for the completed partial isometry. All traces now have the
same denominator n. -/
namespace MIPStar.Connes.Move

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} {Z : Matrix (Fin m) (Fin n) ℂ}

theorem pull_distance (hs : Small Z) (X : CMatrix n) (Y : CMatrix m) :
    hsNorm ((Zᴴ*Z)*X*(Zᴴ*Z) - Zᴴ*Y*Z) ≤ rectHSNorm n (Z*X*Zᴴ - Y) := by
  have ht := hs.adj.shrink n (Z*X*Zᴴ - Y)
  rw [rectHSNorm_eq_hsNorm,conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul] at ht
  simpa only [Matrix.mul_assoc] using ht

end
end MIPStar.Connes.Move

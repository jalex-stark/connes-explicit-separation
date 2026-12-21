import Connes.TerminalProfile

/-! TERMINAL §3. A single coefficient on the input energy is
preserved on pushing a contraction through the partial isometry. -/
namespace MIPStar.Connes.Terminal

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} {Z : Matrix (Fin m) (Fin n) ℂ}

theorem contract (hs : Move.Small Z) : ‖Z‖ ≤ 1 := by
  letI : CStarAlgebra (CMatrix n) := {}
  have t := (CStarAlgebra.norm_le_one_iff_of_nonneg (Zᴴ*Z)
    (posSemidef_conjTranspose_mul_self Z).nonneg).mpr hs.initial
  rw [l2_opNorm_conjTranspose_mul_self] at t
  nlinarith only [t]

variable {p : Profile} (hp : p.Valid)
include hp

end
end MIPStar.Connes.Terminal

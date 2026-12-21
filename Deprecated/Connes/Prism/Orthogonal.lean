import Connes.Prism.Orthogonal
import Deprecated.Connes.Cross.Calc

/-! Declarations formerly in `Connes.Prism.Orthogonal` that no main theorem uses. -/

/-! Two compatible partial readings on the rectangular vector can be compared
even when the tested binary projection has no known mirror. The trace estimate
keeps the loss linear by testing the error against the product being bounded. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square
noncomputable section
variable {d k : ℕ} {P R A B Q D : M k} {a : ℝ}

theorem right_le {X : Rect d k} (p : IsStarProjection P) : size (X*P) ≤ size X := by
  have t := (Wire.at_zero (le_refl (size X))).rproj p
  rw [Matrix.zero_mul] at t
  exact Wire.of_zero t

end
end MIPStar.Connes.Prism

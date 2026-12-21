import Connes.NinePolar
import Connes.SquareSelector

/-! NINE §2. Transport from the origin to every Alice outcome on row one.
Compressing a nontrivial shift back to the origin costs at most 30. -/
namespace MIPStar.Connes.Nine
open Square Win AltPort Matrix Finset
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

abbrev start := g.atC 0
abbrev seed := (g.p 0).E 0

theorem stay : seed g * start g = start g := by
  change seed g * (seed g * T) = _
  rw [← Matrix.mul_assoc,((g.p 0).Eproj 0).isIdempotentElem.eq]
  rfl

theorem off (m : J) : Close (30*ε) (seed g * L (g.u 1 m) (start g)) 0 := by
  have e : 0 ≠ move m := by revert m; decide
  have t := (g.shift_corner (move m) 0).lproj ((g.p 0).Eproj 0)
  rw [plus_zero,← Matrix.mul_assoc _ ((g.p 0).E _),Obs.Eorth _ e,Matrix.zero_mul] at t
  simpa only [Magic.F,Obs.shift_move] using t

end
end MIPStar.Connes.Nine

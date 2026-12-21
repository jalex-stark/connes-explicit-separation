import Connes.Phase3Small.Corners

/-! Preparing the two local polar moves. The estimates charge a half
unit for each coarse sign selector and five units for each corner shift. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Snap T ε)

namespace Snap
variable {i j : I}
def W (i j : I) := (g.q (sep i j)).pick (chosenB i j)

theorem Wproj (i j : I) : IsStarProjection (g.W i j) := Obs.pick_proj _ _

end Snap

namespace Shift
abbrev start := g.atC 0
abbrev seed := (g.p 0).E 0
theorem stay : seed g * start g = start g := by
  change seed g * (seed g * T) = _
  rw [← Matrix.mul_assoc,((g.p 0).Eproj 0).isIdempotentElem.eq]
  rfl

abbrev cell (j : J) (b : I) := (g.q j).P b

theorem middle (j : J) : g.B (move j) = (g.q j).row 1 := by
  rw [g.B_move]
  exact Obs.col_middle _ _

end Shift

namespace Flow
open Shift (start seed stay cell middle)

theorem factor_small : ‖factor‖ ≤ 283/200 := by
  have h := congrArg norm modulus
  rw [norm_mul,norm_star,Complex.norm_ofNat] at h
  nlinarith

theorem pair_band (j : J) (b : I) :
    Square.Close (ε/2) (g.atC (lo j b) + g.atC (hi j b)) (T * band (g.q j) b) := by
  have h := g.link 0 j (sign b 0)
  have a : (fun a => decide (sign a j = sign b 0)) = together (lo j b) (hi j b) :=
    funext ((by decide : ∀ j b a, decide (sign a j = sign b 0) = together (lo j b) (hi j b) a) j b)
  have t : (fun a => decide (colsign a j 0 = sign b 0)) = (fun a => decide (sign a 0 = sign b 0)) :=
    funext ((by decide : ∀ j b a, decide (colsign a j 0 = sign b 0) = decide (sign a 0 = sign b 0)) j b)
  rw [a,t,Obs.split_pair _ (ne j b),Matrix.add_mul] at h
  exact h

abbrev target (x : J) (a : I) := (g.p x).P a

abbrev cut (j : J) (b : I) := g.W (lo j b) (hi j b)
abbrev base (j : J) (b : I) := g.atC (lo j b)

#print axioms factor_small
end Flow

end
end MIPStar.Connes.Phase3Small

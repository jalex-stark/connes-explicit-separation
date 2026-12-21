import Connes.Phase3Small.CanopyGame
import Deprecated.Connes.Phase3Small.Canopy

/-! Declarations formerly in `Connes.Phase3Small.CanopyGame` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Canopy
open Square Matrix Finset Weft Phase3Weft
open Harbor (Rates alice bob)
open Fern (Seed)
noncomputable section
variable {n m l t h k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
  {T : Rect h k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
  (d : Design l m t)

theorem high : Drives D 1000000 := by
  intro a g f P e z y r
  simpa only [Nat.cast_ofNat] using Mast.special D a g f P e z y r

variable {d} {Z : Fin t → Seed m t}

#print axioms high
end
end MIPStar.Connes.Phase3Small.Canopy

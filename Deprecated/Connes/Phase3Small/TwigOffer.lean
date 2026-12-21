import Deprecated.Connes.Phase3Small.TwigOfferBase
import Deprecated.Connes.Phase3Small.TwigGame
import Deprecated.Connes.Phase3Small.CanopyGame

/-! Declarations formerly in `Connes.Phase3Small.TwigOffer` that no main theorem uses. -/

/-! Supply the clipped game and the six side conditions with one and
the same dilated measurement. -/
namespace MIPStar.Connes.Phase3Small.Twig
open Square Matrix Finset Weft Phase3Weft AltPort
open Harbor (Rates)
open Braid.Frame (table)
noncomputable section
variable {l t h k : ℕ} {T : Rect h k} {δ : ℝ}

variable {w : Mask} {τ : Bool} {r : w.p.Centers} {s : Relay l (31+t)} {u : Layout 51 l t}
  {d : Canopy.Design l 31 t} {Z : Fin t → Fern.Seed 31 t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board table)) T δ)
  (drives : Canopy.Drives (reduced D) L)
  (ready : Canopy.Ready (w:=w) τ r s u page d Z L)
  (valid : u.Valid page) (fine : Fine (w:=w) τ r s u d L)
include drives ready valid fine

theorem offer (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧
      Nonempty (Attempt table Y (43288*(6416*(2*(L:ℝ)*δ)))) := by
  obtain ⟨d',k',Y,e,p,safe⟩ := start D drives ready valid fine ht
  exact rebuild p safe e

end
end MIPStar.Connes.Phase3Small.Twig

import Connes.Phase3Gap.Point
import Connes.Phase3Small.BeamBound

/-! The last part of the proof uses only a numerical implication on
the restored board. Keep the same decoding and scoring for all paths. -/
namespace MIPStar.Connes.Phase3Gap.Point
open Phase3Small Square Crown Weft
open Phase3Small.Tide (positive amp enough)
open Double (Readout Roles Test Plan)
open Phase3Small.Mask (played Strong)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

def Reading (c : Board n m) (C : ℝ) : Prop :=
  ∀ {D K r : ℕ} {Y : Rect D K} {η : ℝ}, Attempt c Y η → size Y = 1 →
    C*η ≤ tiny r → Point.Witness (tiny r)

variable [NeZero N] [NeZero M]

end
end MIPStar.Connes.Phase3Gap.Point

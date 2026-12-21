import Connes.Phase3Wing.Slender
import Connes.Phase3Wing.EarlyPass
import Connes.Taper.Combine
import Connes.Twine.Rate

/-! Sector estimates for the comparisons with a common activation level. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Square Prism Matrix AltPort Trit Clip Cross Balance Taper BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
set_option maxRecDepth 65536
set_option maxHeartbeats 4300000

def upper (z : Fin 61 × Fin 61) : ℝ :=
  if z = (1,3) ∨ z = (1,10) then 1220000 else 6810000

def starts : List (Fin 61 × Fin 61) :=
  [(1, 5), (1, 10), (2, 3), (2, 19), (2, 4), (1, 21), (1, 3), (2, 38), (2, 37), (1, 37), (1, 18)]

end
end MIPStar.Connes.Phase3Wing.Foil

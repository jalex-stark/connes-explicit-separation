import Deprecated.Connes.Phase3Wing.HarpBase
import Deprecated.Connes.Phase3Gap.NewForce
import Deprecated.Connes.Phase3Wing.TrussStripe
import Deprecated.Connes.Phase3Wing.CleanReturn
import Deprecated.Connes.Phase3Wing.HarpCheck
import Deprecated.Connes.Phase3Wing.Plate
import Deprecated.Connes.Taper.LineCheck
import Deprecated.Connes.Twine.ShortCheck
import Deprecated.Connes.Phase3Gap.Chord

/-! Declarations formerly in `Connes.Phase3Wing.Harp` that no main theorem uses. -/

/-! The signed board removes a binary question without adding ternary
questions. The missing comparisons use only the first thirteen extensions. -/
namespace MIPStar.Connes.Phase3Wing.Harp
open Matrix AltPort Square Trit Clip Cross Crown
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

theorem unit_weights : ∀ v ∈ game.weights, v.2.2 = 1 := Lace.unit_weights scheme

variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 98 → Square.Obs d}

end MIPStar.Connes.Phase3Wing.Harp

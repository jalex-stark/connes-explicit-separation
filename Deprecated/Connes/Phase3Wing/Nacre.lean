import Deprecated.Connes.Phase3Wing.NacreBase
import Deprecated.Connes.Phase3Wing.Harp
import Deprecated.Connes.Phase3Wing.NacreCheck

/-! Declarations formerly in `Connes.Phase3Wing.Nacre` that no main theorem uses. -/

/-! Reverse one gate's activation and omit a binary calibration.
Reconstruct it using the two observations with opposite activations. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross Crown
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

theorem unit_weights : ∀ v ∈ game.weights, v.2.2 = 1 := Lace.unit_weights scheme

variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 97 → Square.Obs d}

end MIPStar.Connes.Phase3Wing.Nacre

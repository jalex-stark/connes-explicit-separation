import Connes.Phase3Wing.Layer
import Connes.BlockWing.SpanData

/-! A temporary schedule for the three reports needed before collecting
the final directions, with all other incomplete reports postponed. -/
namespace MIPStar.Connes.Phase3Wing
open Square Prism Matrix AltPort Trit Clip Cross BlockWing.Span
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

def early (y : Fin 61) : Lens 98 :=
  match find y with
  | .key i b => .key i b
  | .pair i j p q n =>
    .pair i j p q (if n = 0 then 0 else if y.val ∈ [11,14,15] then 1 else 2)

theorem early_valid : valid scheme early = true := by decide

#print axioms early_valid
end MIPStar.Connes.Phase3Wing

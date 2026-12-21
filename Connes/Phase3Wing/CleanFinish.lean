import Connes.Phase3Wing.EarlyPass
import Connes.Twine.Rate
import Connes.Taper.Combine
import Connes.Phase3Wing.Layer
import Connes.BlockWing.SpanData
import Connes.Phase3Wing.Scores
import Connes.Phase3Wing.CleanAngle
import Connes.Phase3Wing.CleanKey

/-! Convert the transferred angles to the exact list of appended
requests. The last request is an unused singleton. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Square Prism Matrix AltPort Trit Clip Cross BlockWing.Span
noncomputable section
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits 61 k}
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem directs : directPairs 98 guide = true := by decide

#print axioms directs
end
end MIPStar.Connes.Phase3Wing.Refine

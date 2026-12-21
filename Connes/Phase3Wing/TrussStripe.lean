import Connes.Phase3Wing.Layer
import Connes.Prism.Shift
import Connes.Phase3Wing.Center
import Connes.Phase3Wing.Starts
import Connes.Phase3Wing.Compression

/-! The first group of missing comparisons includes two opposite
orientations of the same control. Both arms use the short estimate. -/
namespace MIPStar.Connes.Phase3Wing.Truss
open Foil Square Matrix AltPort Trit Clip Cross Prism BlockWing.Span
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem upper_le (z : Fin 61 × Fin 61) : upper z ≤ 6810000 := by
  unfold upper
  split <;> norm_num

end MIPStar.Connes.Phase3Wing.Truss

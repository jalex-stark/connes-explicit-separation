import Connes.Phase3Obstruction.RayBounds
import Deprecated.Connes.Phase3Obstruction.CometSix

/-! Declarations formerly in `Connes.Phase3Obstruction.RayBounds` that no main theorem uses. -/

/-! Assemble the tighter profile, adapting the order and displacement
proofs from SixGap.Pairs and CrownTwirlBound and the flat bridges from
CenterMotion. The two spectral inequalities now take different inputs. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open AltPort Crown Weighted ConnesSeven Heat ATCutPad ATCutPad.Independent
variable {d : ℕ} {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1200000
open Crown.Grid Residue

theorem Regular.lamp [NeZero d] (g : Regular B δ) : Steep.Bound B.powers (2^11*δ) :=
  Bend.gapMean B.H B.powers (SixGap.markov_powers B) g.orders g.bridges
    (Oriented.targets (a := B.a) (b := B.b) g.cyc g.cd g.oc)

end MIPStar.Connes.Phase3Obstruction.Ray

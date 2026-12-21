import Connes.Phase3Wing.NestPerfect
import Connes.Phase3Wing.NestGame
import Connes.Phase3Wing.Block
import Connes.Phase3Gap.Fare
import Connes.Phase3Gap.PricesL2
import Connes.Twine.FrameEdges
import Connes.FocusWitness
import Connes.Twine.Vector
import Connes.Phase3Gap.Sheet
import Connes.Phase3Wing.Layer
import Connes.Phase3Gap.Six
import Connes.SaberSeal
import Connes.Braid.FrameCycles
import Connes.Twine.FrameCycles
import Connes.Phase3Gap.PanelChord
import Connes.Phase3Gap.PanelWalk
import Connes.Phase3Gap.NewForce
import Connes.Phase3Wing.EarlyPass
import Connes.Twine.Rate
import Connes.Taper.Combine
import Connes.BlockWing.SpanData
import Connes.Phase3Wing.Scores
import Connes.Phase3Wing.Guide

/-! The nested separation at arbitrary obstruction radius. -/
namespace MIPStar.Connes.Phase3Wing.Nest
open Square Crown BlockWing.Span
variable {a r : ℕ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

structure Result (g : CGame) (p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = 4
  nY : g.nY = 4
  nA : g.nA = 55
  nB : g.nB = 32
  weights : g.weights.length = 16
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

end MIPStar.Connes.Phase3Wing.Nest

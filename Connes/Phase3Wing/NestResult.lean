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
import Connes.Phase3Gap.TightTurn
import Connes.Weft.Equal
import Connes.Fold65Edges
import Connes.CrownLetters
import Connes.CarryShift
import Connes.Accel.Walk
import Connes.HingeExtract
import Connes.HingeGames
import Connes.ATCutMass.Channel
import Connes.ATCutMassFit.SixBudget
import Connes.SkewSwing
import Connes.DoubleGames
import Connes.Tradeoff.Shard55
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Tradeoff.SingleWing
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

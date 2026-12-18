import Connes.DuoEncode
import Connes.NineGate
import Connes.NineBob
import Connes.MuxRules
import Connes.Amplify.Table
import Connes.Amplify.Labels
import Connes.DuoRules
import Connes.NineStrategy
import Connes.MuxCompass
import Connes.MuxProduct
import Connes.SquarePerfect
import Connes.NineRead
import Connes.SquarePrecision
import Connes.WideRoute
import Connes.MuxExtract
import Connes.NineSync
import Connes.Weft.Interface
import Connes.MuxMeasure
import Connes.SquarePhase
import Connes.SquareSide
import Connes.MuxFourier
import Connes.MuxTrace
import Connes.DuoNaimark
import Connes.WideOrigin
import Connes.NineCollect
import Connes.Binary.Main
import LeanMipstar.Game.Valid

/-! DUO §7. A complete grid gives a valid explicit game at the
least possible question counts for a perfect commuting separation. -/
namespace MIPStar.Connes.Duo
open Square Crown
variable {n m r b l t : ℕ} {c : Board n m} {w : Grid n m} {C : ℝ}

def Result (A : CGame) (x y p : ℕ) : Prop :=
  A.IsValid ∧ A.nX = 3 ∧ A.nY = 3 ∧ A.nA = x ∧ A.nB = y ∧
  A.weights.length = 9 ∧ A.coValue = 1 ∧ A.qValue ≤ 1 - (1/2:ℝ)^p ∧ A.qValue < 1 ∧
  ∀ D : CGame, D.coValue = 1 → D.qValue < 1 → A.nX ≤ D.nX ∧ A.nY ≤ D.nY

end MIPStar.Connes.Duo

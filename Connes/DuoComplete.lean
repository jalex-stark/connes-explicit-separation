module

public import Connes.DuoEncode
public import Connes.NineGate
public import Connes.NineBob
public import Connes.MuxRules
public import Connes.Amplify.Table
public import Connes.Amplify.Labels
public import Connes.DuoRules
public import Connes.NineStrategy
public import Connes.MuxCompass
public import Connes.MuxProduct
public import Connes.SquarePerfect
public import Connes.NineRead
public import Connes.SquarePrecision
public import Connes.WideRoute
public import Connes.MuxExtract
public import Connes.NineSync
public import Connes.Weft.Interface
public import Connes.MuxMeasure
public import Connes.SquarePhase
public import Connes.SquareSide
public import Connes.MuxFourier
public import Connes.MuxTrace
public import Connes.DuoNaimark
public import Connes.WideOrigin
public import Connes.NineCollect
public import Connes.Binary.Main
public import LeanMipstar.Game.Valid

@[expose] public section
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

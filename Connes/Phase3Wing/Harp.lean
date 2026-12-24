import Connes.Phase3Wing.Halves
import Connes.Phase3Wing.FiberReturn
import Connes.Phase3Wing.LaceBound
import Connes.Phase3Wing.HarpRead
import Connes.Prism.Shift
import Connes.Phase3Wing.HarpTable
import Connes.Phase3Wing.CleanGuide
import Connes.ClipChunks
import Connes.Phase3Wing.HarpReader
import Connes.Phase3Wing.LaceBridge
import Connes.Phase3Wing.VeinPalette
import Connes.Phase3Wing.VeinPivot
import Connes.Phase3Wing.Micro
import Connes.Phase3Wing.LaceDivide
import Connes.Twine.Pins
import Connes.Cross.Sound
import Connes.Taper.Combine
import Connes.Prism.Sound
import Connes.Phase3Wing.Quanta
import Connes.Phase3Wing.VeinEvidence
import Connes.Phase3Wing.Slender
import Connes.Phase3Wing.VeinAssemble

/-! The signed board removes a binary question without adding ternary
questions. The missing comparisons use only the first thirteen extensions. -/
namespace MIPStar.Connes.Phase3Wing.Harp
open Matrix AltPort Square Trit Clip Cross Crown
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

structure Result (g : CGame) (x y n w p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = y
  nA : g.nA = 3
  nB : g.nB = 2
  weights : g.weights.length = n
  unit_weights : ∀ v ∈ g.weights, v.2.2 = 1
  wins : g.wins.length = w
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

theorem close {l y m n b : ℕ} {s : Scheme l y}
    (sz : (Clip.game s).weights.length = n ∧ (Clip.game s).wins.length = m)
    (co : (Clip.game s).coValue = 1) (p : (Clip.game s).qValue ≤ 1 - tiny b) :
    Result (Clip.game s) l y n m b := by
  refine ⟨?_,rfl,rfl,rfl,rfl,sz.1,Lace.unit_weights _,sz.2,co,p,p.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans co)

end MIPStar.Connes.Phase3Wing.Harp

import Connes.Phase3Wing.LaceBound
import Deprecated.Connes.Phase3Wing.LaceGuide

/-! Declarations formerly in `Connes.Phase3Wing.LaceBound` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Wing.Lace
open Matrix AltPort Square Trit Clip Crown
noncomputable section
variable {l w r b : ℕ} {s : Scheme l w} {C : ℝ}
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

structure Result (g : CGame) (x n w p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = 61
  nA : g.nA = 3
  nB : g.nB = 2
  weights : g.weights.length = n
  unit_weights : ∀ v ∈ g.weights, v.2.2 = 1
  wins : g.wins.length = w
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

theorem close {s : Scheme l 61} {m n : ℕ}
    (sz : (Clip.game s).weights.length = n ∧ (Clip.game s).wins.length = m)
    (co : (Clip.game s).coValue = 1) (p : (Clip.game s).qValue ≤ 1 - tiny b) :
    Result (Clip.game s) l n m b := by
  refine ⟨?_,rfl,rfl,rfl,rfl,sz.1,unit_weights _,sz.2,co,p,p.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans co)

namespace Short
open Twine.Short
private theorem apart : Twine.Tally.separate scheme = true := by decide
private theorem live : (Clip.rules scheme).all Rule.relevant = true := by decide
private theorem won : ((Clip.rules scheme).map Twine.Tally.counts).sum = 965 := by decide

theorem exact_size : Twine.Short.game.weights.length = 266 ∧ Twine.Short.game.wins.length = 965 := by
  have h := Twine.Tally.tally apart live
  exact ⟨h.1.trans count,h.2.trans won⟩

end Short

namespace Line
open Taper.Line
private theorem apart : Twine.Tally.separate scheme = true := by decide
private theorem live : (Clip.rules scheme).all Rule.relevant = true := by decide
private theorem won : ((Clip.rules scheme).map Twine.Tally.counts).sum = 954 := by decide

theorem exact_size : Taper.Line.game.weights.length = 263 ∧ Taper.Line.game.wins.length = 954 := by
  have h := Twine.Tally.tally apart live
  exact ⟨h.1.trans count,h.2.trans won⟩

end Line

end
end MIPStar.Connes.Phase3Wing.Lace

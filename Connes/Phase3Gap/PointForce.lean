import Connes.Phase3Gap.PointTransport
import Connes.Phase3Gap.Six
import Connes.Phase3Gap.TightTurn
import Connes.SaberSeal
import Connes.Weft.Equal
import Connes.FocusWitness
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
import Connes.Phase3Weft.Recover

/-! The ordered rows and the unmoved rows have different costs.
Separate that ratio from the loss of the enclosing game. -/
namespace MIPStar.Connes.Phase3Gap.Point
open Square Crown Weft Tradeoff
noncomputable section
variable {n m t l d k z : ℕ} {C : ℝ} {c : Board n m}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

def Forces (o : Weft.Play l t) (z : ℕ) : Prop :=
  ∀ {d k r : ℕ} {T : Rect d k} {ε : ℝ}, Weft.Trial o T ε → size T = 1 →
    ε ≤ tiny (r+z) → Point.Witness (tiny r)

theorem rows {s : Layout n l t} (g : s.Valid c) (read : Point.Reading c C)
    (h : C ≤ 2*2^z) : Forces (s.board c) z := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Phase3Weft.recover g u ht
  apply read q w
  have p : 0 ≤ ε := u.pos
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
  rw [show 2*2^(z:ℕ)*(ε/2) = 2^z*ε by ring]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms rows
end
end MIPStar.Connes.Phase3Gap.Point

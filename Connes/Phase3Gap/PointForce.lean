import Connes.Phase3Gap.PointTransport
import Connes.Phase3Gap.NewForce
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

theorem orig (read : Point.Reading c C)
    (h : C ≤ 4*2^z) : Forces ((Six.plain n).board c) z := by
  intro d k r T ε u ht he
  apply read (Six.attempt (Six.source (c:=c) u)) ht
  have p : 0 ≤ ε := u.pos
  refine le_trans (mul_le_mul_of_nonneg_right h (by positivity)) ?_
  rw [show 4*2^(z:ℕ)*(ε/4) = 2^z*ε by ring]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms rows
#print axioms orig
end
end MIPStar.Connes.Phase3Gap.Point

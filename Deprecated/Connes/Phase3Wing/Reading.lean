import Deprecated.Connes.Phase3Wing.Layer
import Deprecated.Connes.Phase3Gap.Six
import Deprecated.Connes.Phase3Gap.Seven
import Connes.Twine.FrameCycles

/-! Separate the mirror cost of the restored generators from the errors
in the restored relations. The restoring words are exactly the same for
the Braid and Twine programs. Their initial hypotheses differ. -/
namespace MIPStar.Connes.Phase3Wing
open Square Crest Crown
noncomputable section
variable {n m r d k : ℕ} {T : Rect d k} {ε : ℝ}
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def Reading (c : Board n m) (b : ℕ) : Prop :=
  ∀ {d k r : ℕ} {T : Rect d k} {ε : ℝ}, Trial c T ε → size T = 1 →
    ε ≤ tiny (r+b) → Witness (tiny r)

theorem restore_eq (X : Fin 20 → U d) : Twine.restore X = Braid.restore X := by
  funext i
  fin_cases i <;> rfl

theorem mirrors {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step ε T T (X i) (Y i)) (h : 0 ≤ ε) :
    ∀ i, Step (((7:ℕ):ℝ)*ε) T T (Twine.restore X i) (Twine.restore Y i) := by
  rw [restore_eq,restore_eq]
  exact Phase3Gap.Seven.braid m h

theorem twine : Reading Twine.Frame.table 37 := by
  intro d k r T ε s ht he
  have m := Twine.Frame.mirror_all s
  have p := Twine.Frame.limit_pos s
  have v := (Twine.return_to_seed m p (Twine.Frame.small s)).2
  refine Phase3Gap.Six.convert_seed (Y:=Twine.restore (Twine.Frame.partners s)) ?_
    (by positivity) v (Phase3Gap.Six.origin s ht (Phase3Gap.Six.small (by decide) he)) ?_
  · intro i
    exact (mirrors m p i).mono (by unfold Twine.factor; push_cast; linarith only [p])
  · rw [show (2:ℝ)^13*((Twine.factor:ℝ)*Twine.Frame.limit ε) = 2^37*ε by
      unfold Twine.factor Twine.Frame.limit; push_cast; ring]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tiny_mul (by omega))

#print axioms twine
end
end MIPStar.Connes.Phase3Wing

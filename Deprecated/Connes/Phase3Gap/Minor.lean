import Connes.Phase3Gap.Minor
import Deprecated.Connes.Phase3Gap.Chord

/-! Declarations formerly in `Connes.Phase3Gap.Minor` that no main theorem uses. -/

/-! Use just sixteen comparison units for the five original cyclic
relations. Conjugation still uses the full input price. -/
namespace MIPStar.Connes.Phase3Gap.Minor
open Square Crest Cyclic
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
  {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxHeartbeats 1600000

section

variable (m : ∀ i, Moves Z η 1 (X i) (Y i))
  (h : Basic (Bound Z η 16) X) (p : 0 ≤ η)
include m h

end

def low (η : ℝ) := 2*(2*(28*η))

theorem apply_lifts {X : Fin 48 → U d} (p : 0 ≤ η) (h : Chord.Pair (Bound Z η 1344) X (-1)) :
    Chord.Single (Bound (Cyclic.State Z) (low η) 48) (Cyclic.Lift X) (-1) := by
  rw [show Bound Z η 1344 = Bound Z (28*η) 48 by
    unfold Bound
    push_cast
    rw [show (1344:ℝ)*η = 48*(28*η) by ring]] at h
  exact Chord.lift (by positivity) (Chord.mirror (by positivity) h)

variable (m : ∀ i, Step η Z Z (X i) (Y i)) (p : 0 ≤ η)
include m p

theorem braid (h : Braid.Rows (Bound Z η 16) X (-1)) :
    TestCore (State Z) (low η) (Lift (Braid.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3,h.c7,h.c8,h.c9,h.c10⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

theorem saber (h : BlockBias.Saber.Full (Bound Z η 1) X (-1)) :
    TestCore (State Z) (low η) (Lift (BlockBias.Saber.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3.weaken (by decide) p,h.c7.weaken (by decide) p,h.c8.weaken (by decide) p,h.c9.weaken (by decide) p,h.c10.weaken (by decide) p⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

#print axioms braid
#print axioms saber
end
end MIPStar.Connes.Phase3Gap.Minor

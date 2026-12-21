import Connes.Phase3Gap.Sheet
import Deprecated.Connes.Phase3Gap.Cyclic
import Deprecated.Connes.Phase3Gap.Prices

/-! Declarations formerly in `Connes.Phase3Gap.Sheet` that no main theorem uses. -/

/-! Lift the four cyclic conclusions, once along a two-sheeted
reflection and once diagonally over the three sheets of the lamp. -/
namespace MIPStar.Connes.Phase3Gap.Cyclic
open Square Crest
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 1600000

section
open Arch

end

section
open Narrow

end

def fine (η : ℝ) := 2*(2*(64*η))

variable {X : Fin 20 → U d} {Y : Fin 20 → U k}
  (m : ∀ i, Step η Z Z (X i) (Y i)) (p : 0 ≤ η)
include m p

theorem braid (h : Braid.Rows (Bound Z η 48) X (-1)) :
    TestCore (State Z) (fine η) (Lift (Braid.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3,h.c7,h.c8,h.c9,h.c10⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

theorem saber (h : BlockBias.Saber.Full (Bound Z η 48) X (-1)) :
    TestCore (State Z) (fine η) (Lift (BlockBias.Saber.restore X)) := by
  have u := both (fun i => moves (m i)) ⟨h.c3,h.c7,h.c8,h.c9,h.c10⟩ p
  exact triple (by positivity) (double (by positivity) u.1 u.2)

#print axioms braid
#print axioms saber
end
end MIPStar.Connes.Phase3Gap.Cyclic

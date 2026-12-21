import Connes.SquarePair

/-! Declarations formerly in `Connes.SquarePair` that no main theorem uses. -/

/-! SQUARES §3.2. A tested side yields agreement on the sum of two
coordinate vectors. This includes the identity sides in magic columns. -/
namespace MIPStar.Connes.Square

open Matrix AltPort Win
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} {i j : I}

namespace Magic

variable (g : Magic T ε)

theorem Pair.swap {g : Magic T ε} {x : U d} {s : U k}
    (h : g.Pair i j x s) : g.Pair j i x s := by
  rw [Pair,add_comm]; exact h

end Magic
end
end MIPStar.Connes.Square

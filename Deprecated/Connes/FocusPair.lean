import Connes.FocusPair
import Deprecated.Connes.FocusCorner

/-! Declarations formerly in `Connes.FocusPair` that no main theorem uses. -/

/-! FOCUS §2. Extraction from two tested sides.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

variable {i j : I}

namespace Sharp

variable (g : Sharp T ε)

theorem Pair.swap {g : Sharp T ε} {x : U d} {s : U k}
    (h : g.Pair i j x s) : g.Pair j i x s := by
  rw [Pair,add_comm]; exact h

end Sharp

namespace Sharp
variable {d k : ℕ} {ε a b : ℝ} {T : Rect d k} {i j l : I}
  {x y : U d} {s t : U k}

variable (g : Sharp T ε)

variable {g}

end Sharp

variable {a : ℝ} {l : I} {x y z : U d} {s t v : U k}

end
end MIPStar.Connes.Square

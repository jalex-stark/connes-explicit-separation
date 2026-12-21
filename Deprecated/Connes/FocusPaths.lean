import Connes.FocusPaths
import Deprecated.Connes.FocusPair

/-! Declarations formerly in `Connes.FocusPaths` that no main theorem uses. -/

/-! FOCUS §3. Direction from one path.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}
namespace Attempt
variable (s : Attempt c T ε)

theorem Exchange.mono {s : Attempt c T ε} (h : s.Exchange a y i j) (p : a ≤ b) :
    s.Exchange b y i j := fun x f r => (h x f r).mono p

end Attempt

namespace Attempt
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y y' : Fin m} {i j l w : I} {f h : Bool}

variable (s : Attempt c T ε)

variable {s}

end Attempt

end
end MIPStar.Connes.Square

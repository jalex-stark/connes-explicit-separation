import Connes.SquareExchange
import Deprecated.Connes.SquareBoard

/-! Declarations formerly in `Connes.SquareExchange` that no main theorem uses. -/

/-! LINEAR §2. Uniform exchange at a Bob side, valid for every gate
testing the side and in either physical orientation. -/
namespace MIPStar.Connes.Square

open Win
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}

namespace Trial
variable (s : Trial c T ε)

theorem Exchange.mono {s : Trial c T ε} (h : s.Exchange a y i j) (p : a ≤ b) :
    s.Exchange b y i j := fun x f r => (h x f r).mono p

/-- Combining two directed bounds gives exchange on any occurrence. -/
theorem combine (h : s.frame.diag i j (s.B y) ≤ a) (g : s.frame.diag j i (s.B y) ≤ a) :
    s.Exchange (4*ε+(a+a)) y i j :=
  fun _ _ r => (s.pair r).exchange r.ne h g

end Trial
end
end MIPStar.Connes.Square

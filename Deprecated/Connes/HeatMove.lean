import Connes.HeatMove
import Deprecated.Connes.HeatSeries

/-! Declarations formerly in `Connes.HeatMove` that no main theorem uses. -/

/-! HEAT §3. Rotation permutes the five entries up to the cube and
the first two commutators. The exceptional shear has length eight
when measured against the Euclidean displacement. -/
namespace MIPStar.Connes.Heat
open AltPort Crown Weighted ConnesSeven Finset

variable {d : ℕ} {B : Six d} {X : CMatrix d} {δ : ℝ}

theorem base_moves {A : Base d} (g : A.Inputs δ) : Moves (initial A) δ :=
  ⟨g.cycle,g.ra,g.rb,g.ta,g.tb,g.tc,g.te,g.move⟩

namespace Moves
variable (g : Moves B δ)
include g

end Moves
end MIPStar.Connes.Heat

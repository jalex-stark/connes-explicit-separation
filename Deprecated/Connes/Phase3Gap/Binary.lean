import Connes.Phase3Gap.Binary

/-! Declarations formerly in `Connes.Phase3Gap.Binary` that no main theorem uses. -/

/-! State binary gaps in the same units as the perfect games,
retaining the non-unit commuting value. The sharper fractional
coefficient remains in the original result. -/
namespace MIPStar.Connes.Phase3Gap.Binary
open Crown Phase3Wing.Loom
variable {k m x y b r : ℕ} {g : CGame}

theorem split (p : k+m=98) (h : ¬ Point.Witness (tiny r)) :
    Result (slice p) (61+k) (61+m) (2*r+99) :=
  roundDown (slice_of p h)

#print axioms split
end MIPStar.Connes.Phase3Gap.Binary

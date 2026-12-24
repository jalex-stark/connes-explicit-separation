import Connes.Phase3Gap.FlintBinary
import Deprecated.Connes.Phase3Wing.Silica
import Deprecated.Connes.Phase3Wing.Nacre
import Deprecated.Connes.PinScore.Honest
import Deprecated.Connes.EchoClip
import Deprecated.Connes.SyncScore.Strong
import Deprecated.Connes.ThinRepeat.Commuting

/-! Declarations formerly in `Connes.Phase3Gap.FlintBinary` that no main theorem uses. -/

/-! State binary gaps in the same units as the perfect games,
retaining the non-unit commuting value. The sharper fractional
coefficient remains in the original result. -/
namespace MIPStar.Connes.Phase3Gap.FlintBinary
open Crown Phase3Wing.Silica
variable {k m x y b r : ℕ} {g : CGame}

theorem split (p : k+m=97) (h : ¬ Point.Witness (tiny r)) :
    Result (slice p) (60+k) (60+m) (2*r+99) :=
  roundDown (slice_of p h)

theorem narrow (h : ¬ Point.Witness (tiny r)) :
    Result Phase3Wing.Silica.thin 60 157 (2*r+99) :=
  roundDown (thin_of h)

end MIPStar.Connes.Phase3Gap.FlintBinary

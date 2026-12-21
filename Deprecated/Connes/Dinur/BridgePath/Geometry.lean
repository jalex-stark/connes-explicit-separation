import Connes.Dinur.BridgePath.Geometry
import Deprecated.Connes.Dinur.BridgePath.Path

/-! Declarations formerly in `Connes.Dinur.BridgePath.Geometry` that no main theorem uses. -/

/-! One common coordinate space V for the labelled spaces S. The character
outcomes may be arbitrary functions of the underlying answers. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {J L R U V A B : Type} [AddGroup U] [AddGroup V]

variable [Fintype J] [Fintype L] [Fintype R] [Fintype U] [Fintype V]

namespace Geometry
variable {ν : Law L R} {D : Source J U} {H : Twist U} (G : Geometry ν D H V)

theorem sample_swap (C : Grid L U V A B) (z : L × R) :
    G.sample C.swap z = (G.sample C z).swap := rfl

end Geometry
end MIPStar.Connes.Dinur.BridgePath

import Connes.Ease.Pad
import Deprecated.Connes.Move.Main

/-! Declarations formerly in `Connes.Ease.Pad` that no main theorem uses. -/

/-! The identity extension of Move.Pad at the new common dimension for FINITE2 §7.
Pad every unitary by the identity on the same spare space. -/
namespace MIPStar.Connes.Ease

open Matrix AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d h : ℕ}

theorem pad_right (u : UnitaryMatrix d) :
    (pad d u).val * inclusion d = inclusion d * u.val := extend_right _

end
end MIPStar.Connes.Ease

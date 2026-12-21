import Connes.Weighted.Channels
import Deprecated.Connes.Weighted.Local

/-! Declarations formerly in `Connes.Weighted.Channels` that no main theorem uses. -/

/-! All intermediate maps are positive unital contractions. Work with
linear maps to sum price functionals before selecting a corner. -/
namespace MIPStar.Connes.Weighted

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d h n : ℕ} {F G : Chan d}

theorem mid_eq (B : Base d) (n : ℕ) (X : CMatrix d) : mid B n X = B.middle n X := rfl

theorem block_eq (B : Base d) (n : ℕ) (X : CMatrix d) :
    block B n X = B.smooth n X := rfl

end
end MIPStar.Connes.Weighted

import Connes.Dinur.BridgePath.Extension
import Deprecated.Connes.Dinur.BridgePath.Geometry

/-! Declarations formerly in `Connes.Dinur.BridgePath.Extension` that no main theorem uses. -/

/-! Extension from the sampled masks to uniform independent masks. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1000000

variable {L R J U V A B ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

namespace Board
variable (S : Board L A B ι κ)

variable [Fintype U] [AddGroup U] [AddGroup V]

theorem cubeMean_nn (C : Grid L U V A B) (H : Twist U) (x : ι × κ → ℂ) :
    0 ≤ S.cubeMean C H x unif :=
  sum_nonneg fun w _ => mul_nonneg (unif_nn w)
    (sum_nonneg fun u _ => mul_nonneg (unif_nn u) (sq_nonneg _))

variable [Fintype J] [Nonempty J] {D : Source J U}

end Board

variable [Fintype L] [Fintype R] [Fintype J] [Fintype U] [Fintype V]
  [AddGroup U] [AddGroup V] {ν : Law L R} {D : Source J U} {H : Twist U}

namespace Geometry
variable (G : Geometry ν D H V) {C : Grid L U V A B} {S : Board L A B ι κ}

variable [Nonempty J] {d : ℕ} {T : Tests L A B}
  {x : ι × κ → ℂ} {y : L → ι × κ → ℂ} {a e₂ e₃ m₂ m₃ : ℝ}

end Geometry
end MIPStar.Connes.Dinur.BridgePath

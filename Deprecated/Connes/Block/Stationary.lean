import Connes.Block.Stationary
import Deprecated.Connes.Block.Corners
import Deprecated.Connes.DriftFlow

/-! Declarations formerly in `Connes.Block.Stationary` that no main theorem uses. -/

/-! Two conditional marginals, clipped height differences, and the resulting
squared-cost estimates in NORMALIZATION.md §§2 and 6.2. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound ConnesDrift Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} {A B : Alg d} (Q : Resolution B)

theorem preserves_one : Preserves Q 1 :=
  ⟨(unitary _).one_mem,fun k => by rw [one_mul,mul_one]⟩

variable [NeZero d] {F : Frame A} (W : Weights F)

end
end MIPStar.Connes.Block

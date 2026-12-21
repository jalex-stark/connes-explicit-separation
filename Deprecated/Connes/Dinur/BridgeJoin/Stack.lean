import Connes.Dinur.BridgeJoin.Stack

/-! Declarations formerly in `Connes.Dinur.BridgeJoin.Stack` that no main theorem uses. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The flag, the summary, and the two seeds form a single branch label.
Make both copies in the tensor factors, and use the same local projectors
on every vector. -/

variable {ι κ A B C : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]

omit [DecidableEq ι] [DecidableEq κ] in
theorem root_smul_sq (p : ℝ) (hp : 0 ≤ p) (v : ι × κ → ℂ) :
    sq (Real.sqrt p • v) = p * sq v := by
  rw [sq, star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul,
    Real.mul_self_sqrt hp]
  simp [Complex.real_smul,sq]

end MIPStar.Connes.Dinur.BridgeJoin

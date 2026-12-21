import Connes.Dinur.BridgeJoin.Charge
import Deprecated.Connes.Dinur.BridgeJoin.Stack

/-! Declarations formerly in `Connes.Dinur.BridgeJoin.Charge` that no main theorem uses. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The two uses of the matching have opposite orientation. Each one
spends at most one minus the exact mass of the matched summaries. -/
variable {F K L R ι κ : Type} [Fintype F] [Fintype K] [Fintype L] [Fintype R]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (μ : Law F)

variable {X Y A B I J : Type} [Fintype A] [Fintype B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (S : Side F K L R X A I ι) (T : Side F K R L Y B J κ)
variable [Nonempty X] [Nonempty Y] (v : ι × κ → ℂ)

theorem pass_nn : 0 ≤ pass μ S T v :=
  sum_nonneg fun f _ => mul_nonneg (μ.pos _) (sum_nonneg fun k _ =>
    pair_nn v (S.mean_nn f k) (T.mean_nn f k))

end MIPStar.Connes.Dinur.BridgeJoin

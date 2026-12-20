import Connes.GapFormal.FlowInitial

/-! costreuse.tex eq:returnflow and costrest.tex. Reduction to the
single-insertion joint point inequality, with explicit source charge. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


/-- Deduce the static inequality from coverage and the local insertion bound (eq:returnflow). -/
theorem fixed_charge {K : Op ι} (p : Covers S (Ramp.priceOp S K))
    (j : Sufficient S (Ramp.priceOp S K)) : Ramp.Static S K := by
  intro X a b
  apply le_trans (reward_initial a b)
  apply le_of_mul_le_mul_left _ θ_pos
  have e := base_bound S (initial_pos b) p j (initial_upper a)
  rw [cost_initial,energy_initial] at e
  rw [Ramp.digest]
  norm_num [θ] at e ⊢
  linarith only [e]

/-- The geometric inverse dominates its positive input (eq:returnflow). -/
lemma reserve_lower {X : Op ι} (h : 0 ≤ X) : X ≤ resol S X := by
  have e := step_resol S X
  rw [step_eq] at e
  exact e.ge.trans (sub_le_self _ (smul_nonneg alpha_pos.le (L_pos S _ (resol_pos S h))))

#print axioms fixed_charge
#print axioms reserve_lower
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

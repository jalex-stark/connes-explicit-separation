import Connes.GapFormal.FlowCompose

/-! costreuse.tex. Energy payment by the joint Lipschitz bound. -/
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

variable {X : Op ι} (a : 0 ≤ X)

/-- The average commutator sum is twice the pinching energy (sec:reuse). -/
lemma motion_avg (h : Xᴴ = X) :
    readings S (fun P => motion P X) = 2*energy S X := by
  simp only [readings,motion_eq _ h,Draw.scale,Draw.sub,Draw.const,energy,
    D,← m_left,mixed_trace]

/-- Pinching energy is nonnegative (sec:reuse). -/
lemma energy_nn (h : Xᴴ = X) : 0 ≤ energy S X := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
  rw [← motion_avg S h]
  exact Draw.nn _ fun _ => Draw.nn _ fun _ => sum_nonneg fun _ _ => sqF_nn _

omit [Nonempty F] in
/-- The two penalty commutators share one motion bound (sec:reuse). -/
lemma motion_share (P : Projectors F ι) :
    motion P (fc a first) + decay*motion P (fc a second) ≤ motion P X := by
  simp only [motion,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => comm_budget a a (P.E i)

/-- Both penalty energies fit the original energy budget (sec:reuse). -/
lemma energy_share :
    energy S (fc a first) + decay*energy S (fc a second) ≤ energy S X := by
  have e := readings_mono S (fun P => motion_share a P)
  have h : ∀ (f g : Projectors F ι → ℝ), readings S (fun P => f P + decay*g P) =
      readings S f + decay*readings S g := by
    intros; simp only [readings,Draw.add,Draw.scale]
  rw [h,motion_avg S (fc_herm a first),motion_avg S (fc_herm a second),
    motion_avg S a.posSemidef.isHermitian.eq] at e
  linarith only [e]

#print axioms energy_nn
#print axioms energy_share
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

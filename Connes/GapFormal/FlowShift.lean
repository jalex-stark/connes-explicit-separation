import Connes.GapFormal.FlowPotential

/-! costreuse.tex eq:returnflow. Quadratic remainders for the two costs. -/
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

variable (P T Y : Op ι)

variable (s : ℝ)

/-- The line pinching average acts linearly on a perturbation (eq:returnflow). -/
lemma D_shift : D S (T+s • Y) = D S T + s • D S Y := by
  simp only [D,pinch_shift,m_add,m_scale]

/-- Expand the energy of the perturbed operator (eq:returnflow). -/
lemma energy_shift : energy S (T+s • Y) =
    energy S T + 2*s*energyPair S T Y + s^2*energy S Y := by
  have h : tr (Y*D S T) = tr (T*D S Y) := by rw [← D_trace,rotate]
  simp only [energy,energyPair,D_shift,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_sub,tr_add,tr_sub,tr_smul,h,rotate Y T]
  ring

omit [Fintype ι] in
/-- The difference from the scalar upper price is Hermitian (eq:returnflow). -/
lemma slack_star (a : 0 ≤ T) : (slack T)ᴴ = slack T := by
  rw [slack,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,star_trivial,
    a.posSemidef.isHermitian.eq]

omit [Fintype ι] in
/-- A perturbation subtracts the same displacement from the slack (eq:returnflow). -/
lemma slack_shift : slack (T+s • Y) = slack T - s • Y := by
  rw [slack,slack,sub_add_eq_sub_sub]

/-- Expand the quadratic cost along the proposed insertion (eq:returnflow). -/
lemma cost_shift (p : 0 ≤ P) (a : 0 ≤ T) (b : 0 ≤ Y) :
    cost P (T+s • Y) =
      cost P T - 2*s*tr (P*(slack T*Y)) + s^2*tr (P*(Y*Y)) := by
  have h := tr_flip p.posSemidef.isHermitian.eq b.posSemidef.isHermitian.eq (slack_star T a)
  simp only [cost,slack_shift,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,tr_sub,tr_smul,h]
  ring

/-- The trace radius bounds each operator in the domain (eq:returnflow). -/
lemma domain_ceiling (p : T ∈ domain ι) : T ≤ radius ι • (1:Op ι) :=
  (le_mass p.1).trans (smul_le_smul_of_nonneg_right (domain_bound p) zero_le_one)

/-- Use the clipped cubic remainder along a feasible perturbation (eq:returnflow). -/
lemma reward_shift (a : T ∈ domain ι) (b : T+s • Y ∈ domain ι) :
    spectral clipped T - s*tr (fc a.1 demand*Y) - s^2*radius ι*sqF Y ≤
      spectral clipped (T+s • Y) := by
  have h := clipped_trace a.1 b.1 radius_nn (domain_ceiling T a) (domain_ceiling _ b)
  rw [add_sub_cancel_left,Matrix.mul_smul,tr_smul,Block.sq_scale] at h
  linarith only [h]

#print axioms energy_shift
#print axioms cost_shift
#print axioms reward_shift
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

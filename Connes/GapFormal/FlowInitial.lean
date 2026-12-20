import Connes.GapFormal.FlowMaximum

/-! costreuse.tex at the ramp's initial penalty, using the retained
gain from costrest.tex. -/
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

variable {X : Op ι} (a : 0 ≤ X) (b : X ≤ 1)

/-- Initial penalty associated with a normalized ramp cutoff (sec:reuse). -/
def initial (X : Op ι) := β • (1-X)

/-- The affine slope is positive (sec:reuse). -/
lemma beta_pos : 0 < β := by norm_num [β]

/-- The initial penalty of a contraction is positive (sec:reuse). -/
lemma initial_pos (b : X ≤ 1) : 0 ≤ initial X :=
  smul_nonneg beta_pos.le (sub_nonneg.mpr b)

include a in
/-- The initial penalty lies below the scalar cap (sec:reuse). -/
lemma initial_upper : initial X ≤ β • (1:Op ι) :=
  smul_le_smul_of_nonneg_left (sub_le_self _ a) beta_pos.le

/-- Pinching energy scales quadratically (sec:reuse). -/
lemma scale_energy (X : Op ι) (r : ℝ) : energy S (r • X) = r^2*energy S X := by
  have g : D S (r • X) = r • D S X := by
    simp only [D,pinch,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,m_scale]
  rw [energy,g,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    tr_smul,tr_smul,tr_smul,tr_smul,energy]
  ring

/-- Compute the energy of the initial penalty (sec:reuse). -/
lemma energy_initial (X : Op ι) : energy S (initial X) = β^2*energy S X := by
  have e : energy S 1 = 0 := by rw [energy,D_one,sub_self]
  have f : energyPair S 1 X = 0 := by
    rw [energyPair,Matrix.mul_sub,tr_sub,← D_trace,D_one,sub_self]
  have h := energy_shift S 1 X (-1)
  rw [neg_one_smul,← sub_eq_add_neg,e,f] at h
  rw [initial,scale_energy,h]
  ring

/-- Compute the quadratic price of the initial penalty (sec:reuse). -/
lemma cost_initial (P X : Op ι) : cost P (initial X) = β^2*tr (P*X^2) := by
  have f : slack (initial X) = β • X := by
    rw [slack,initial,smul_sub,sub_sub_cancel]
  simp only [cost,f,pow_two,Matrix.smul_mul,Matrix.mul_smul,tr_smul]
  ring

include b in
/-- The initial corrected gain covers the ramp reward (sec:reuse). -/
lemma reward_initial : Ramp.reward a ≤ spectral cash (initial X) := by
  let f : ℝ → ℝ := β • (1-id : ℝ → ℝ)
  have h : fc a f = initial X := by
    unfold f
    rw [map_smul,map_sub,map_one,fc_id,initial]
  have p : 0 ≤ fc a f := by rw [h]; exact initial_pos b
  rw [← h,spectral_eq p,fc_comp,Ramp.reward]
  apply mono
  apply fc_le
  intro i
  have q : Penalty.affine (BridgeLift.eig a i) = 1 - f (BridgeLift.eig a i) := by
    simp only [f,Penalty.affine,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,id_eq,smul_eq_mul]
    ring
  rw [Function.comp_apply,q,Function.comp_apply]
  exact retained_le _

#print axioms energy_initial
#print axioms reward_initial
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

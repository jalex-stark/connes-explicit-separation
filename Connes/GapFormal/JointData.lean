import Connes.GapFormal.BatchIteration

/-! Dinur/paper/costweighted.tex. Interface between the operator
bounds from the two measurements and the spectral test for eq:bothprice.
V is the primary variance on the opposite space and E is D(N). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

open Fee
variable [DecidableEq ι]

/-- Linear scalar term and quadratic batch term retained in the recurrence (eq:bothprice). -/
def reserve (T U : Op ι) :=
  (Fee.s*Fee.m) • U + K₀ • (T-Fee.m • U)^2

/-- Operator bounds and recurrences needed by the joint spectral comparison (eq:bothprice). -/
structure Joint (T U C V N E : Op ι) : Prop where
  tp : 0 ≤ T
  tu : T ≤ (1+ε) • (1 : Op ι)
  up : 0 ≤ U
  uu : U ≤ 1
  cp : 0 ≤ C
  lower : Fee.m • V + (Fee.m/(1-Fee.m)) • (T-U)^2 ≤ C
  upper : C ≤ 1 - (1-T)^2
  np : 0 ≤ N
  nu : N ≤ 1
  free : Commute (1-N) C
  recurrence :
    N ≤ (1-α) • (Fee.s • T - reserve T U) + α • (1-(1-T)^2) + α • ((1-T)*N*(1-T))
  start :
    E ≤ (2:ℝ) • T + (1-T)*N*(1-T) - T*N*T - (1-N)*C

namespace Joint
variable {T U C V N E : Op ι} (j : Joint T U C V N E)
include j

/-- The complement of the mixed loss is Hermitian (eq:bothprice). -/
lemma ys : (1-T)ᴴ = 1-T := by
    rw [conjTranspose_sub,conjTranspose_one,j.tp.posSemidef.isHermitian.eq]
/-- The square of the complement is bounded by the identity (eq:bothprice). -/
lemma ysquare : (1-T)^2 ≤ 1 := sub_nonneg.mp (j.cp.trans j.upper)
/-- The batch component of the mixed loss is Hermitian (eq:bothprice). -/
lemma budget_star : (T-Fee.m • U)ᴴ = T-Fee.m • U := by
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,j.tp.posSemidef.isHermitian.eq,
    j.up.posSemidef.isHermitian.eq]

/-- The retained terms form a positive operator (eq:bothprice). -/
lemma reserve_pos : 0 ≤ reserve T U :=
  add_nonneg (smul_nonneg (mul_nonneg s_pos.le m_pos.le) j.up)
    (smul_nonneg K_pos.le (Channel.sq_pos j.budget_star))

/-- The spent effect commutes with the mixed variance (eq:bothprice). -/
lemma nc : Commute N C := by
  have h := j.free
  unfold Commute SemiconjBy at h
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one] at h
  exact sub_right_inj.mp h

end Joint

#print axioms Joint.ysquare
#print axioms Joint.reserve_pos
#print axioms Joint.nc
end Channel
end MIPStar.GapFormal.ScalePrice

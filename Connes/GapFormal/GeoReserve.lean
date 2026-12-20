import Connes.GapFormal.PriceOperators

/-! Dinur/paper/costweighted.tex. Jensen for the geometric
conjugations and their comparison with S = p(T)−N. -/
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

variable {T U C V N E : Op ι}

open BridgeLift
namespace Joint
variable (j : Joint T U C V N E)

/-- Bound a sandwich by a convex combination of sandwiches (sec:weighted). -/
lemma geom_convex {A : Op ι} (h : 0 ≤ A) (B : Op ι) :
    ((1-α) • (1 : Op ι) + α • B)ᴴ*A*((1-α) • (1 : Op ι) + α • B) ≤
      (1-α) • A + α • (Bᴴ*A*B) := by
  have e := smul_nonneg (mul_nonneg alpha_pos.le (sub_nonneg.mpr alpha_lt.le))
    (sand_nn h (1-B))
  rw [← sub_nonneg]
  convert e using 1
  simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_smul,star_trivial,
    conjTranspose_one,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

/-- Conjugate the retained terms by the geometric weight (sec:weighted). -/
def saved := j.W * reserve T U * j.W

/-- The conjugated reserve is positive (sec:weighted). -/
lemma saved_pos : 0 ≤ j.saved := self_nn j.reserve_pos j.W_star

/-- The conjugated reserve is bounded by one step of its recurrence (sec:weighted). -/
lemma saved_step : j.saved ≤ (1-α) • reserve T U + α • ((1-T)*j.saved*(1-T)) := by
  have h := geom_convex j.reserve_pos (j.W*(1-T))
  rw [← j.W_eq,j.W_star,conjTranspose_mul,j.W_star,j.ys] at h
  simp only [saved,Matrix.mul_assoc] at h ⊢
  exact h

/-- The difference between the price and spent effect dominates one recurrence step
(sec:weighted). -/
lemma shortfall :
    (1-α) • reserve T U + α • ((1-T)*(j.P-N)*(1-T)) ≤ j.P-N := by
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl j.recurrence).trans_eq ?_
  conv => rhs; rw [j.P_eq]
  rw [Matrix.mul_sub (1-T) j.P N,Matrix.sub_mul _ _ (1-T),smul_sub,smul_sub]
  abel

include j in
/-- A survival sandwich preserves a nonnegative scalar upper bound (sec:weighted). -/
lemma carry (a : ℝ) (ha : 0 ≤ a) {X : Op ι} (h : X ≤ a • (1 : Op ι)) :
    (1-T)*X*(1-T) ≤ a • (1 : Op ι) := by
  have e := HS.push_le h (1-T)
  rw [j.ys,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← pow_two] at e
  exact e.trans (smul_le_smul_of_nonneg_left j.ysquare ha)

/-- The price minus the spent effect covers the conjugated reserve (sec:weighted). -/
theorem save : j.saved ≤ j.P - N := by
  apply sub_nonpos.mp
  apply remove_tail (Y:=(1-T)*(j.saved-(j.P-N))*(1-T)) _
    alpha_pos.le alpha_lt _ (fun r hr h => j.carry r hr h)
  · rw [conjTranspose_sub,conjTranspose_sub,j.P_star,j.np.posSemidef.isHermitian.eq,
      j.saved_pos.posSemidef.isHermitian.eq]
  · refine (sub_le_sub j.saved_step j.shortfall).trans_eq ?_
    rw [Matrix.mul_sub (1-T) j.saved (j.P-N),Matrix.sub_mul _ _ (1-T),smul_sub]
    abel

#print axioms saved_step
#print axioms save
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice

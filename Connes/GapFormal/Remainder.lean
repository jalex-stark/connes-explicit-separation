import Connes.GapFormal.Quadrature
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! Dinur/paper/power.tex, eq:res. Pointwise operator bound at one quadrature node. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X A : Op ι}
variable (hx : 0 ≤ X) (ha : 0 ≤ A) {p : ℝ}

/-- The contraction is positive, so its square is dominated by the first power (eq:res). -/
lemma res_square_le (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    gram (p • res hx p) ≤ p • res hx p := by
  rw [gram, res, ← map_smul, act_hermitian, ← map_mul]
  apply act_mono
  intro i
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, rat]
  have hn := mul_nonneg (sub_nonneg.mpr hp.2) (eig_nonneg hx i)
  have hd := add_pos_of_nonneg_of_pos hn hp.1
  apply mul_le_of_le_one_left (mul_nonneg hp.1.le (inv_nonneg.mpr hd.le))
  rw [← div_eq_mul_inv, div_le_one hd]
  exact le_add_of_nonneg_left hn

/-- The noncommutative cross terms cancel in the difference of the two resolvent numerators
(eq:res). -/
private lemma cross_den (X A : Op ι) (p : ℝ) :
    den A p * (X - 1) - (A - 1) * den X p = X - A := by
  simp only [den, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- First divided difference in compactified coordinates. Order of factors is essential (eq:res). -/
lemma offset_difference (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (X - 1) * res hx p - (A - 1) * res ha p = res ha p * (X - A) * res hx p := by
  have hc : (A - 1) * res ha p = res ha p * (A - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, res_mul, block]
  rw [hc]
  conv_rhs => rw [← cross_den X A p, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc (res ha p) (den A p), res_den ha hp, Matrix.one_mul,
    ← Matrix.mul_assoc (res ha p) (A - 1), Matrix.mul_assoc _ (den X p),
    den_res hx hp, Matrix.mul_one]

/-- Rational entropy integrand in functional calculus (eq:res). -/
def chargeAt (p : ℝ) := (X - 1) * block hx p

/-- The linear term cancels on taking the conditional mean (eq:res). -/
def linearAt (p : ℝ) (U : Op ι) :=
  U * block ha p + p • ((A - 1) * res ha p * U * res ha p)

/-- Exact noncommutative remainder, before estimating the square (eq:res). -/
lemma remainder (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    chargeAt hx p - chargeAt ha p - linearAt ha p (X - A) =
      ((X - A) * res ha p)ᴴ * (p • res hx p) * ((X - A) * res ha p) := by
  have h : chargeAt hx p - chargeAt ha p =
      (X - A) * block ha p + (X - 1) * (block hx p - block ha p) := by
    unfold chargeAt
    noncomm_ring
  rw [h, linearAt, add_sub_add_left_eq_sub, block_difference hx ha hp]
  simp only [conjTranspose_mul, conjTranspose_sub, res_star,
    hx.posSemidef.isHermitian.eq, ha.posSemidef.isHermitian.eq,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  congr 1
  simp only [← Matrix.mul_assoc, ← Matrix.sub_mul]
  rw [offset_difference hx ha hp]

/-- eq:res in one block with the first-order term left explicit. -/
theorem node_bound (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    gram (block hx p - block ha p) ≤ chargeAt hx p - chargeAt ha p -
      linearAt ha p (X - A) := by
  rw [remainder hx ha hp, block_difference hx ha hp, Matrix.mul_assoc]
  simpa only [gram, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    using star_left_conjugate_le_conjugate (res_square_le hx hp) ((X - A) * res ha p)

#print axioms node_bound
end MIPStar.GapFormal

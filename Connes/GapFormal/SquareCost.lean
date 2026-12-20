import Connes.GapFormal.Diagonal

/-! Dinur/paper/costexpose.tex, eq:expbudget. Operator form of the weighted
Cauchy estimate. The test matrix T is shared by all quadrature nodes. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X A : Op ι}

omit [DecidableEq ι] in
/-- Bound the cross term by completing the weighted square (eq:expbudget). -/
private lemma completion {W : Op ι} (hW : 0 ≤ W) (H U T : Op ι) :
    Tᴴ * (Hᴴ*W*U) + (Hᴴ*W*U)ᴴ * T ≤ Uᴴ*W*U + Tᴴ*(Hᴴ*W*H)*T := by
  have h := (Matrix.nonneg_iff_posSemidef.mp hW).conjTranspose_mul_mul_same (U-H*T)
  rw [← sub_nonneg]
  refine h.nonneg.trans_eq ?_
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    hW.posSemidef.isHermitian.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

variable (hx : 0 ≤ X) (ha : 0 ≤ A) (c : Penalty) {p : ℝ}

/-- Expand the weighted Gram matrix in the two resolvent terms (eq:expbudget). -/
private lemma weighted_gram (p : ℝ) (U : Op ι) :
    Uᴴ * weight hx c p * U =
      c.a • (Uᴴ * shrink hx p * U) - c.b • gram (shrink hx p * U) := by
  simp only [weight, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    gram, conjTranspose_mul, shrink_star, Matrix.mul_assoc]

/-- Exact integrand of the matrix entropy remainder, including the derivative term
(eq:expbudget). -/
def charge (p : ℝ) :=
  chargeAt hx p - chargeAt ha p - linearAt ha p (X-A)

/-- Control the full Gram difference at a single resolvent node (eq:expbudget). -/
lemma full_node (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    gram (block hx p - block ha p) ≤ charge hx ha p := node_bound hx ha hp

/-- Weighted two-cost inequality at one node, before choosing the dual variable (eq:expbudget). -/
theorem dual_node (hp : p ∈ Set.Ioc (0:ℝ) 1) (T : Op ι) :
    let D := block hx p - block ha p
    let B := (block hx p)ᴴ * D
    c.b • gram D + (Tᴴ * B + Bᴴ * T) ≤
      c.a • charge hx ha p + Tᴴ * nodePrice hx c p * T := by
  let U := (X-A)*res ha p
  have h := completion (weight_pos hx c hp) (offset hx c p) U T
  have he : block hx p - block ha p = shrink hx p * U := by
    rw [block_difference hx ha hp,Matrix.mul_assoc]
    rfl
  have hf : Uᴴ * shrink hx p * U = charge hx ha p := (remainder hx ha hp).symm
  rw [offset_price hx c hp,offset_cross hx c hp,Matrix.mul_assoc (block hx p)ᴴ,
    weighted_gram,hf,← he] at h
  dsimp only
  exact (add_le_add_right h (c.b • gram (block hx p - block ha p))).trans_eq (by abel)

#print axioms full_node
#print axioms dual_node
end MIPStar.GapFormal.Image

import Connes.GapFormal.PolarRect

/-! Dinur/paper/costcoherent.tex eq:coherent. Sandwiched real
trace pairings. A partial polar factor suffices on the full side. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable [DecidableEq ι] {X A B : Op ι}

/-- Insert an operator between the two positive square roots (eq:coherent). -/
def sandwich (h : 0 ≤ X) (A : Op ι) := root h*A*root h

/-- Evaluate the inner product of two sandwiched matrices by cyclic trace (eq:coherent). -/
theorem sand_dot (h : 0 ≤ X) (ha : Aᴴ = A) (B : Op ι) :
    dot (sandwich h A) (sandwich h B) = tr (X*A*X*B) := by
  rw [dot,sandwich,sandwich,conjTranspose_mul,conjTranspose_mul,root_star,ha]
  calc
    _ = tr (root h*(A*X*B)*root h) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc (root h) (root h),root_sq]
    _ = _ := by rw [cycle,root_sq]; simp only [Matrix.mul_assoc]

/-- Trace formula for the squared norm of a self-adjoint sandwich (eq:coherent). -/
lemma sand_sq (h : 0 ≤ X) (ha : Aᴴ = A) :
    sqF (sandwich h A) = tr (X*A*X*A) := sand_dot h ha A

/-- Bound the sandwiched energy of a positive contraction by a linear trace (eq:coherent). -/
lemma sand_bound (h : 0 ≤ X) (ha : 0 ≤ A) (hu : A ≤ 1) :
    sqF (sandwich h A) ≤ tr (X*A*X) := by
  have hp : 0 ≤ X*A*X := by
    simpa only [h.posSemidef.isHermitian.eq] using
      (ha.posSemidef.conjTranspose_mul_mul_same X).nonneg
  rw [sand_sq h ha.posSemidef.isHermitian.eq]
  exact (bound_right hu hp).trans_eq (by rw [Matrix.mul_one])

omit [DecidableEq ι] in
/-- The real trace of a square is bounded by the squared norm (eq:coherent). -/
lemma tr_sq_le (X : Op ι) : tr (X*X) ≤ sqF X := by
  have e := sqF_nn (Xᴴ-X)
  rw [diff,adj,dot,conjTranspose_conjTranspose] at e
  linarith only [e]

omit [DecidableEq ι] in
/-- Twice the sum of two squared norms bounds the squared norm of the sum (eq:coherent). -/
lemma plus_le (X Y : Matrix ι κ ℂ) : sqF (X+Y) ≤ 2*sqF X+2*sqF Y := by
  have h := sqF_nn (X-Y)
  rw [diff] at h
  rw [plus]
  linarith only [h]

/-- An orthogonal block of a Hermitian contraction (eq:coherent). -/
lemma sand_block (h : 0 ≤ X) {C : Op ι} (hc : Orth C) (hb : Bᴴ = B) :
    sqF (sandwich h (C*B*C)) ≤ sqF (C*B*(C*X*C)) := by
  rw [sand_sq h (by rw [conjTranspose_mul,conjTranspose_mul,hc.star,hb,Matrix.mul_assoc])]
  apply le_trans _ (tr_sq_le _)
  apply le_of_eq
  rw [cycle _ _ (C*B*C)]
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc,hc.sq]
  rw [rotate _ C]
  simp only [← Matrix.mul_assoc,hc.sq]

#print axioms sand_dot
#print axioms sand_bound
#print axioms sand_block
end MIPStar.GapFormal.HS

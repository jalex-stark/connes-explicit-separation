import Connes.GapFormal.Frobenius

/-! Dinur/paper/costcoherent.tex eq:coherent. Trace positivity and
contraction on either side of a rectangular matrix. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {A B : Op ι}

/-- A positive matrix has nonnegative real trace (eq:coherent). -/
lemma positive (h : 0 ≤ A) : 0 ≤ tr A := (Complex.nonneg_iff.mp h.posSemidef.trace_nonneg).1

/-- Real trace is monotone in positive semidefinite order (eq:coherent). -/
lemma mono (h : A ≤ B) : tr A ≤ tr B := by
  rw [← sub_nonneg,← tr_sub]
  exact positive (sub_nonneg.mpr h)

/-- Congruence by a rectangular map preserves order (eq:coherent). -/
lemma push_le (h : A ≤ B) (C : Matrix ι κ ℂ) : Cᴴ*A*C ≤ Cᴴ*B*C := by
  have e := ((sub_nonneg.mpr h).posSemidef.conjTranspose_mul_mul_same C).nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at e

/-- Congruence by the adjoint of a rectangular map preserves order (eq:coherent). -/
lemma pull_le (h : A ≤ B) (C : Matrix κ ι ℂ) : C*A*Cᴴ ≤ C*B*Cᴴ := by
  simpa only [conjTranspose_conjTranspose] using push_le h Cᴴ

/-- The trace of a product of two positive matrices is nonnegative (eq:coherent). -/
lemma positive_pair [DecidableEq ι] (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ tr (A*B) := by
  obtain ⟨X,h⟩ : ∃ X : Op ι, A = Xᴴ*X := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [h,rotate (Xᴴ * X),← Matrix.mul_assoc,cycle]
  exact positive (hb.posSemidef.mul_mul_conjTranspose_same X).nonneg

/-- Order is preserved inside the trace with a fixed positive right factor (eq:coherent). -/
lemma bound_left [DecidableEq ι] {C : Op ι} (h : A ≤ B) (hc : 0 ≤ C) :
    tr (A*C) ≤ tr (B*C) := by
  have he := positive_pair (sub_nonneg.mpr h) hc
  rwa [Matrix.sub_mul,tr_sub,sub_nonneg] at he

/-- Order is preserved inside the trace with a fixed positive left factor (eq:coherent). -/
lemma bound_right [DecidableEq ι] {C : Op ι} (h : A ≤ B) (hc : 0 ≤ C) :
    tr (C*A) ≤ tr (C*B) := by
  rw [rotate C,rotate C]
  exact bound_left h hc

/-- A left contraction decreases the Hilbert–Schmidt norm (eq:coherent). -/
lemma left [DecidableEq ι] {V : Matrix κ ι ℂ} (h : Vᴴ*V ≤ 1) (Y : Matrix ι τ ℂ) :
    sqF (V*Y) ≤ sqF Y := by
  have e := mono (push_le h Y)
  rw [Matrix.mul_one] at e
  simpa only [sqF,dot,conjTranspose_mul,Matrix.mul_assoc] using e

/-- A right contraction decreases the Hilbert–Schmidt norm (eq:coherent). -/
lemma right [DecidableEq ι] {V : Matrix ι κ ℂ} (h : V*Vᴴ ≤ 1) (Y : Matrix τ ι ℂ) :
    sqF (Y*V) ≤ sqF Y := by
  rw [← adj,← adj Y,conjTranspose_mul]
  exact left (by rw [conjTranspose_conjTranspose]; exact h) Yᴴ

/-- The column Gram matrix is positive semidefinite (eq:coherent). -/
lemma gram_nn (X : Matrix ι κ ℂ) : 0 ≤ Xᴴ*X := (posSemidef_conjTranspose_mul_self _).nonneg

/-- The row Gram matrix is positive semidefinite (eq:coherent). -/
lemma gram_star_nn (X : Matrix ι κ ℂ) : 0 ≤ X*Xᴴ := (posSemidef_self_mul_conjTranspose _).nonneg

/-- An orthogonal projection is positive (eq:coherent). -/
lemma proj_pos (h : Orth A) : 0 ≤ A := by simpa only [h.star,h.sq] using gram_nn A

/-- An orthogonal projection is bounded by the identity (eq:coherent). -/
lemma proj_le [DecidableEq ι] (h : Orth A) : A ≤ 1 :=
  sub_nonneg.mp (proj_pos (Moving.orth_complement h))

/-- Left projection contracts the squared norm (eq:coherent). -/
lemma proj_left [DecidableEq ι] (h : Orth A) (Y : Matrix ι κ ℂ) :
    sqF (A*Y) ≤ sqF Y := left (by rw [h.star,h.sq]; exact proj_le h) Y

/-- Right projection contracts the squared norm (eq:coherent). -/
lemma proj_right [DecidableEq ι] (h : Orth A) (Y : Matrix κ ι ℂ) :
    sqF (Y*A) ≤ sqF Y := right (by rw [h.star,h.sq]; exact proj_le h) Y

#print axioms positive_pair
#print axioms left
#print axioms right
#print axioms proj_left
end MIPStar.GapFormal.HS

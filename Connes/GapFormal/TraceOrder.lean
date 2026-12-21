import Connes.GapFormal.SeparateRead

/-! Dinur/paper/costcoherent.tex eq:coherent and costflow.tex.
Real Hilbert-Schmidt pairings in the computational bases. The matrix
representing a bipartite vector has its left index first. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section

/-- Real part of trace, without dimension normalization. -/
def tr (X : Op ι) := X.trace.re

/-- Real Hilbert–Schmidt inner product of rectangular complex matrices. -/
def dot (X Y : Matrix ι κ ℂ) := tr (Xᴴ * Y)
/-- Squared Hilbert–Schmidt norm. -/
def sqF (X : Matrix ι κ ℂ) := dot X X

/-- Read a rectangular matrix as a vector on the product index. -/
def flat (X : Matrix ι κ ℂ) (i : ι × κ) := X i.1 i.2
/-- Reshape a bipartite vector into its coefficient matrix. -/
def rect (x : ι × κ → ℂ) := Matrix.of (fun i j => x (i,j))

/-- Cyclic interchange of two compatible factors in the real trace. -/
lemma rotate (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) : tr (A*B) = tr (B*A) := by
  rw [tr,tr,trace_mul_comm]

/-- Move the final factor to the front of a three-factor trace. -/
lemma cycle (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) (C : Matrix τ ι ℂ) :
    tr (A*B*C) = tr (C*A*B) := by rw [tr,tr,trace_mul_cycle]

/-- The real trace is invariant under adjoint. -/
lemma star_tr (X : Op ι) : tr Xᴴ = tr X := by simp [tr]

/-- Real trace preserves addition. -/
lemma tr_add (X Y : Op ι) : tr (X+Y) = tr X+tr Y := by simp [tr]
/-- Real trace preserves subtraction. -/
lemma tr_sub (X Y : Op ι) : tr (X-Y) = tr X-tr Y := by simp [tr]
/-- Factor a real scalar out of the trace. -/
lemma tr_smul (r : ℝ) (X : Op ι) : tr (r • X) = r*tr X := by
  rw [tr,tr,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring
/-- Commute real trace with a finite sum. -/
lemma tr_sum {T : Type} (s : Finset T) (X : T → Op ι) :
    tr (∑ i ∈ s, X i) = ∑ i ∈ s, tr (X i) := by simp only [tr,trace_sum,Complex.re_sum]

/-- Flattening preserves the real inner product. -/
lemma flat_dot (X Y : Matrix ι κ ℂ) : ip (flat X) (flat Y) = dot X Y := by
  simp only [ip,dot,tr,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
    dotProduct,Pi.star_apply,flat,Fintype.sum_prod_type]
  rw [sum_comm]

/-- Flattening preserves the squared norm. -/
lemma flat_sq (X : Matrix ι κ ℂ) : BridgeJoin.sq (flat X) = sqF X := flat_dot X X

/-- Reshaping preserves the squared norm. -/
lemma rect_sq (x : ι × κ → ℂ) : sqF (rect x) = BridgeJoin.sq x := (flat_sq (rect x)).symm

omit [Fintype τ] [Fintype θ] in
/-- The right tensor action becomes multiplication by the transpose on the right. -/
lemma flat_mul (X : Matrix ι κ ℂ) (A : Matrix τ ι ℂ) (B : Matrix θ κ ℂ) :
    (A ⊗ₖ B) *ᵥ flat X = flat (A*X*Bᵀ) := by
  funext z
  simp only [flat,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The squared Hilbert–Schmidt norm is nonnegative. -/
lemma sqF_nn (X : Matrix ι κ ℂ) : 0 ≤ sqF X := (sq_nonnegative _).trans_eq (flat_sq X)

/-- The real Hilbert–Schmidt pairing is symmetric. -/
lemma dot_sym (X Y : Matrix ι κ ℂ) : dot X Y = dot Y X := by
  rw [← flat_dot,← flat_dot,ip_sym]

/-- Cauchy inequality for the real Hilbert–Schmidt pairing. -/
lemma cs (X Y : Matrix ι κ ℂ) : dot X Y ^ 2 ≤ sqF X*sqF Y := by
  rw [← flat_dot,← flat_sq,← flat_sq]
  exact cauchy ..

/-- Taking the adjoint preserves the squared norm. -/
lemma adj (X : Matrix ι κ ℂ) : sqF Xᴴ = sqF X := by
  rw [sqF,sqF,dot,dot,conjTranspose_conjTranspose,rotate]

/-- Expand the squared Hilbert–Schmidt distance. -/
lemma diff (X Y : Matrix ι κ ℂ) : sqF (X-Y) = sqF X+sqF Y-2*dot X Y := by
  rw [← flat_sq,← flat_sq,← flat_sq,← flat_dot]
  exact sq_sub (flat X) (flat Y)

/-- Expand the squared Hilbert–Schmidt norm of a sum. -/
lemma plus (X Y : Matrix ι κ ℂ) : sqF (X+Y) = sqF X+sqF Y+2*dot X Y := by
  rw [← flat_sq,← flat_sq,← flat_sq,← flat_dot]
  exact sq_plus (flat X) (flat Y)

end

/-! Dinur/paper/costcoherent.tex eq:coherent. Trace positivity and
contraction on either side of a rectangular matrix. -/
variable {A B : Op ι}

/-- A positive matrix has nonnegative real trace. -/
lemma positive (h : 0 ≤ A) : 0 ≤ tr A := (Complex.nonneg_iff.mp h.posSemidef.trace_nonneg).1

/-- Real trace is monotone in positive semidefinite order. -/
lemma mono (h : A ≤ B) : tr A ≤ tr B := by
  rw [← sub_nonneg,← tr_sub]
  exact positive (sub_nonneg.mpr h)

/-- Congruence by a rectangular map preserves order. -/
lemma push_le (h : A ≤ B) (C : Matrix ι κ ℂ) : Cᴴ*A*C ≤ Cᴴ*B*C := by
  have e := ((sub_nonneg.mpr h).posSemidef.conjTranspose_mul_mul_same C).nonneg
  rwa [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at e

/-- Congruence by the adjoint of a rectangular map preserves order. -/
lemma pull_le (h : A ≤ B) (C : Matrix κ ι ℂ) : C*A*Cᴴ ≤ C*B*Cᴴ := by
  simpa only [conjTranspose_conjTranspose] using push_le h Cᴴ

/-- The trace of a product of two positive matrices is nonnegative. -/
lemma positive_pair [DecidableEq ι] (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ tr (A*B) := by
  obtain ⟨X,h⟩ : ∃ X : Op ι, A = Xᴴ*X := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [h,rotate (Xᴴ * X),← Matrix.mul_assoc,cycle]
  exact positive (hb.posSemidef.mul_mul_conjTranspose_same X).nonneg

/-- Order is preserved inside the trace with a fixed positive right factor. -/
lemma bound_left [DecidableEq ι] {C : Op ι} (h : A ≤ B) (hc : 0 ≤ C) :
    tr (A*C) ≤ tr (B*C) := by
  have he := positive_pair (sub_nonneg.mpr h) hc
  rwa [Matrix.sub_mul,tr_sub,sub_nonneg] at he

/-- Order is preserved inside the trace with a fixed positive left factor. -/
lemma bound_right [DecidableEq ι] {C : Op ι} (h : A ≤ B) (hc : 0 ≤ C) :
    tr (C*A) ≤ tr (C*B) := by
  rw [rotate C,rotate C]
  exact bound_left h hc

/-- A left contraction decreases the Hilbert–Schmidt norm. -/
lemma left [DecidableEq ι] {V : Matrix κ ι ℂ} (h : Vᴴ*V ≤ 1) (Y : Matrix ι τ ℂ) :
    sqF (V*Y) ≤ sqF Y := by
  have e := mono (push_le h Y)
  rw [Matrix.mul_one] at e
  simpa only [sqF,dot,conjTranspose_mul,Matrix.mul_assoc] using e

/-- A right contraction decreases the Hilbert–Schmidt norm. -/
lemma right [DecidableEq ι] {V : Matrix ι κ ℂ} (h : V*Vᴴ ≤ 1) (Y : Matrix τ ι ℂ) :
    sqF (Y*V) ≤ sqF Y := by
  rw [← adj,← adj Y,conjTranspose_mul]
  exact left (by rw [conjTranspose_conjTranspose]; exact h) Yᴴ

/-- The column Gram matrix is positive semidefinite. -/
lemma gram_nn (X : Matrix ι κ ℂ) : 0 ≤ Xᴴ*X := (posSemidef_conjTranspose_mul_self _).nonneg

/-- The row Gram matrix is positive semidefinite. -/
lemma gram_star_nn (X : Matrix ι κ ℂ) : 0 ≤ X*Xᴴ := (posSemidef_self_mul_conjTranspose _).nonneg

/-- An orthogonal projection is positive. -/
lemma proj_pos (h : Orth A) : 0 ≤ A := by simpa only [h.star,h.sq] using gram_nn A

/-- An orthogonal projection is bounded by the identity. -/
lemma proj_le [DecidableEq ι] (h : Orth A) : A ≤ 1 :=
  sub_nonneg.mp (proj_pos (Moving.orth_complement h))

/-- Left projection contracts the squared norm. -/
lemma proj_left [DecidableEq ι] (h : Orth A) (Y : Matrix ι κ ℂ) :
    sqF (A*Y) ≤ sqF Y := left (by rw [h.star,h.sq]; exact proj_le h) Y

/-- Right projection contracts the squared norm. -/
lemma proj_right [DecidableEq ι] (h : Orth A) (Y : Matrix κ ι ℂ) :
    sqF (Y*A) ≤ sqF Y := right (by rw [h.star,h.sq]; exact proj_le h) Y

end MIPStar.GapFormal.HS

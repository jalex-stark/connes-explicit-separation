import Connes.GapFormal.Stack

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

/-- Real part of trace, without dimension normalization (eq:coherent). -/
def tr (X : Op ι) := X.trace.re

/-- Real Hilbert–Schmidt inner product of rectangular complex matrices (eq:coherent). -/
def dot (X Y : Matrix ι κ ℂ) := tr (Xᴴ * Y)
/-- Squared Hilbert–Schmidt norm (eq:coherent). -/
def sqF (X : Matrix ι κ ℂ) := dot X X

/-- Read a rectangular matrix as a vector on the product index (eq:coherent). -/
def flat (X : Matrix ι κ ℂ) (i : ι × κ) := X i.1 i.2
/-- Reshape a bipartite vector into its coefficient matrix (eq:coherent). -/
def rect (x : ι × κ → ℂ) := Matrix.of (fun i j => x (i,j))

/-- Cyclic interchange of two compatible factors in the real trace (eq:coherent). -/
lemma rotate (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) : tr (A*B) = tr (B*A) := by
  rw [tr,tr,trace_mul_comm]

/-- Move the final factor to the front of a three-factor trace (eq:coherent). -/
lemma cycle (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) (C : Matrix τ ι ℂ) :
    tr (A*B*C) = tr (C*A*B) := by rw [tr,tr,trace_mul_cycle]

/-- The real trace is invariant under adjoint (eq:coherent). -/
lemma star_tr (X : Op ι) : tr Xᴴ = tr X := by simp [tr]

/-- Real trace preserves addition (eq:coherent). -/
lemma tr_add (X Y : Op ι) : tr (X+Y) = tr X+tr Y := by simp [tr]
/-- Real trace preserves subtraction (eq:coherent). -/
lemma tr_sub (X Y : Op ι) : tr (X-Y) = tr X-tr Y := by simp [tr]
/-- Factor a real scalar out of the trace (eq:coherent). -/
lemma tr_smul (r : ℝ) (X : Op ι) : tr (r • X) = r*tr X := by
  rw [tr,tr,trace_smul,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring
/-- Commute real trace with a finite sum (eq:coherent). -/
lemma tr_sum {T : Type} (s : Finset T) (X : T → Op ι) :
    tr (∑ i ∈ s, X i) = ∑ i ∈ s, tr (X i) := by simp only [tr,trace_sum,Complex.re_sum]

/-- Flattening preserves the real inner product (eq:coherent). -/
lemma flat_dot (X Y : Matrix ι κ ℂ) : ip (flat X) (flat Y) = dot X Y := by
  simp only [ip,dot,tr,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
    dotProduct,Pi.star_apply,flat,Fintype.sum_prod_type]
  rw [sum_comm]

/-- Flattening preserves the squared norm (eq:coherent). -/
lemma flat_sq (X : Matrix ι κ ℂ) : BridgeJoin.sq (flat X) = sqF X := flat_dot X X

/-- Reshaping preserves the squared norm (eq:coherent). -/
lemma rect_sq (x : ι × κ → ℂ) : sqF (rect x) = BridgeJoin.sq x := (flat_sq (rect x)).symm

omit [Fintype τ] [Fintype θ] in
/-- The right tensor action becomes multiplication by the transpose on the right (eq:coherent). -/
lemma flat_mul (X : Matrix ι κ ℂ) (A : Matrix τ ι ℂ) (B : Matrix θ κ ℂ) :
    (A ⊗ₖ B) *ᵥ flat X = flat (A*X*Bᵀ) := by
  funext z
  simp only [flat,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The squared Hilbert–Schmidt norm is nonnegative (eq:coherent). -/
lemma sqF_nn (X : Matrix ι κ ℂ) : 0 ≤ sqF X := (sq_nonnegative _).trans_eq (flat_sq X)

/-- The real Hilbert–Schmidt pairing is symmetric (eq:coherent). -/
lemma dot_sym (X Y : Matrix ι κ ℂ) : dot X Y = dot Y X := by
  rw [← flat_dot,← flat_dot,ip_sym]

/-- Cauchy inequality for the real Hilbert–Schmidt pairing (eq:coherent). -/
lemma cs (X Y : Matrix ι κ ℂ) : dot X Y ^ 2 ≤ sqF X*sqF Y := by
  rw [← flat_dot,← flat_sq,← flat_sq]
  exact cauchy ..

/-- Taking the adjoint preserves the squared norm (eq:coherent). -/
lemma adj (X : Matrix ι κ ℂ) : sqF Xᴴ = sqF X := by
  rw [sqF,sqF,dot,dot,conjTranspose_conjTranspose,rotate]

/-- Expand the squared Hilbert–Schmidt distance (eq:coherent). -/
lemma diff (X Y : Matrix ι κ ℂ) : sqF (X-Y) = sqF X+sqF Y-2*dot X Y := by
  rw [← flat_sq,← flat_sq,← flat_sq,← flat_dot]
  exact sq_sub (flat X) (flat Y)

/-- Expand the squared Hilbert–Schmidt norm of a sum (eq:coherent). -/
lemma plus (X Y : Matrix ι κ ℂ) : sqF (X+Y) = sqF X+sqF Y+2*dot X Y := by
  rw [← flat_sq,← flat_sq,← flat_sq,← flat_dot]
  exact sq_plus (flat X) (flat Y)

#print axioms flat_mul
#print axioms rect_sq
#print axioms cs
#print axioms diff
end MIPStar.GapFormal.HS

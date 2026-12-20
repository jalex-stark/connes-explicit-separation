import Connes.GapFormal.TracePVM
import Connes.GapFormal.Sandwich

/-! Dinur/paper/costcoherent.tex, costenergy.tex eq:varD.
Pinching by a PVM and its action on an individual block. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Connes.Dinur.BridgePath

variable {P : Type} [Fintype P] [DecidableEq ι] (C : Projectors P ι)

/-- Pinching, linear on all matrices including non-Hermitian inputs (eq:varD). -/
def pinch (X : Op ι) := ∑ p, C.E p*X*C.E p

/-- Off-diagonal part with respect to the measurement blocks (eq:varD). -/
def off (X : Op ι) := X-pinch C X

/-- A left outcome selects its block of the pinched matrix (eq:varD). -/
lemma pinch_left (X : Op ι) (p : P) : C.E p * pinch C X = C.E p * X * C.E p := by
  rw [pinch,Matrix.mul_sum,sum_eq_single p]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.proj]
  · intro q _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,proj_orthogonal C p q (Ne.symm h),
      Matrix.zero_mul,Matrix.zero_mul]
  · simp

/-- A right outcome selects its block of the pinched matrix (eq:varD). -/
lemma pinch_right (X : Op ι) (p : P) : pinch C X * C.E p = C.E p * X * C.E p := by
  rw [pinch,Matrix.sum_mul,sum_eq_single p]
  · rw [Matrix.mul_assoc,C.proj]
  · intro q _ h
    rw [Matrix.mul_assoc,proj_orthogonal C q p h,Matrix.mul_zero]
  · simp

/-- A right outcome of the remainder has left support in its complement (eq:varD). -/
lemma off_right (X : Op ι) (p : P) : off C X * C.E p = (1-C.E p)*X*C.E p := by
  rw [off,Matrix.sub_mul,pinch_right,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]

/-- Each diagonal block of the remainder vanishes (eq:varD). -/
lemma off_block (X : Op ι) (p : P) : C.E p * off C X * C.E p = 0 := by
  rw [Matrix.mul_assoc,off_right,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub,
    Matrix.mul_one,C.proj,sub_self,Matrix.zero_mul,Matrix.zero_mul]

/-- Pinching commutes with adjoint (eq:varD). -/
lemma pinch_star (X : Op ι) : (pinch C X)ᴴ = pinch C Xᴴ := by
  simp only [pinch,conjTranspose_sum,conjTranspose_mul,proj_star,Matrix.mul_assoc]

/-- Pinching preserves the identity (eq:varD). -/
lemma pinch_one : pinch C 1 = 1 := by
  simp only [pinch,Matrix.mul_one,C.proj,C.sum]

/-- Pinching is monotone in positive semidefinite order (eq:varD). -/
lemma pinch_mono {A B : Op ι} (h : A ≤ B) : pinch C A ≤ pinch C B := by
  apply sum_le_sum
  intro p _
  simpa only [proj_star] using push_le h (C.E p)

/-- Pinching preserves positivity (eq:varD). -/
lemma pinch_pos {A : Op ι} (h : 0 ≤ A) : 0 ≤ pinch C A := by
  simpa [pinch] using pinch_mono C h

/-- Pinching contracts the Hilbert–Schmidt norm (eq:varD). -/
lemma pinch_sq (X : Op ι) : sqF (pinch C X) ≤ sqF X := by
  rw [← resolve_r C (pinch C X),← resolve_r C X]
  apply sum_le_sum
  intro p _
  rw [pinch_right,Matrix.mul_assoc]
  exact proj_left (orth C p) _

/-- The remainder of a self-adjoint matrix is self-adjoint (eq:varD). -/
lemma off_star {X : Op ι} (h : Xᴴ = X) : (off C X)ᴴ = off C X := by
  rw [off,conjTranspose_sub,pinch_star,h]

/-- Off-diagonal part of an effect is a Hermitian contraction (eq:varD). -/
theorem off_contraction {A : Op ι} (h : 0 ≤ A) (hu : A ≤ 1) :
    (off C A)ᴴ * off C A ≤ 1 := by
  have hl := pinch_pos C h
  have hv := (pinch_mono C hu).trans_eq (pinch_one C)
  have h₁ : 0 ≤ 1-off C A := sub_nonneg.mpr ((sub_le_self _ hl).trans hu)
  have h₂ : 0 ≤ 1+off C A := by
    rw [off,← add_sub_assoc]
    exact sub_nonneg.mpr (hv.trans (le_add_of_nonneg_right h))
  have hm : Commute (1-off C A) (1+off C A) := by
    unfold Commute SemiconjBy
    noncomm_ring
  have e := hm.mul_nonneg h₁ h₂
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,add_comm (off C A) _,
    add_sub_add_right_eq_sub] at e
  rw [off_star C h.posSemidef.isHermitian.eq]
  exact sub_nonneg.mp e

#print axioms pinch_sq
#print axioms off_contraction
end MIPStar.GapFormal.HS

import Connes.GapFormal.Diagonal

/-! Dinur/paper/costexpose.tex, the common map. A left inverse on the support
is enough. No positivity away from zero is assumed. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 800000

variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Factor the image projector through the original map (sec:expose). -/
structure RangeFactor (F : Matrix τ ι ℂ) where
  H : Matrix ι τ ℂ
  hermitian : (F*H)ᴴ = F*H
  hit : F*H*F = F

omit [DecidableEq τ] in
/-- Construct a self-adjoint generalized inverse on the support (sec:expose). -/
private lemma pinverse {X : Op ι} (h : 0 ≤ X) :
    ∃ U : Op ι, Uᴴ = U ∧ X*U*X = X := by
  refine ⟨act h (fun i => (eig h i)⁻¹),act_hermitian ..,?_⟩
  have e : eig h * (fun i => (eig h i)⁻¹) * eig h = eig h := by
    funext i
    change eig h i * (eig h i)⁻¹ * eig h i = _
    by_cases he : eig h i = 0
    · rw [he,zero_mul,zero_mul]
    · rw [mul_inv_cancel₀ he,one_mul]
  have t := congrArg (act h) e
  rwa [map_mul,map_mul,act_eig] at t

omit [DecidableEq τ] in
/-- A support inverse yields a range factor even for a singular map (sec:expose). -/
theorem range_factor (F : Matrix τ ι ℂ) : Nonempty (RangeFactor F) := by
  obtain ⟨U,hU,h⟩ := pinverse (posSemidef_conjTranspose_mul_self F).nonneg
  let H := U * Fᴴ
  have hP : (F*H)ᴴ = F*H := by
    simp only [H,conjTranspose_mul,conjTranspose_conjTranspose,hU,Matrix.mul_assoc]
  have hm : Fᴴ * (F*H*F) = Fᴴ*F := by
    unfold H
    simpa only [Matrix.mul_assoc] using h
  refine ⟨⟨H,hP,?_⟩⟩
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  have he : Fᴴ * (F*H*F - F) = 0 := by rw [Matrix.mul_sub,hm,sub_self]
  rw [conjTranspose_sub,conjTranspose_mul,Matrix.sub_mul,he]
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc _ Fᴴ,he,
    Matrix.mul_zero,Matrix.mul_zero,sub_self]

namespace RangeFactor
variable {F : Matrix τ ι ℂ} (R : RangeFactor F)

/-- Orthogonal projection onto the range of the original map (sec:expose). -/
def P : Op τ := F*R.H

omit [DecidableEq ι] [DecidableEq τ] in
/-- The range projection is self-adjoint (sec:expose). -/
lemma starP : R.Pᴴ = R.P := R.hermitian

omit [DecidableEq ι] [DecidableEq τ] in
/-- The range projection is idempotent (sec:expose). -/
lemma idempotent : R.P * R.P = R.P := by
  change R.P * (F*R.H) = F * R.H
  rw [← Matrix.mul_assoc,show R.P * F = F from R.hit]

omit [DecidableEq ι] [DecidableEq τ] in
/-- Pulling the original Gram matrix through the support inverse gives the projection
(sec:expose). -/
lemma HGram : R.Hᴴ * gram F * R.H = R.P := by
  have h : R.Pᴴ * R.P = R.P := by rw [R.starP,R.idempotent]
  simpa only [P,gram,conjTranspose_mul,Matrix.mul_assoc] using h

omit [DecidableEq ι] [DecidableEq τ] in
/-- Express a projected Gram matrix with one projection between the two factors (sec:expose). -/
lemma gram_range (D : Matrix τ ι ℂ) :
    gram (R.P * D) = Dᴴ * R.P * D := by
  simp only [gram,conjTranspose_mul,R.starP,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc R.P R.P,R.idempotent]

omit [DecidableEq ι] in
/-- The complement of the range projection is positive (sec:expose). -/
lemma complement_pos : 0 ≤ (1:Op τ) - R.P := by
  have h := (posSemidef_conjTranspose_mul_self ((1:Op τ)-R.P)).nonneg
  simpa only [conjTranspose_sub,conjTranspose_one,R.starP,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,R.idempotent,sub_self,sub_zero] using h

#print axioms gram_range
#print axioms complement_pos
end RangeFactor
#print axioms range_factor
end MIPStar.GapFormal.Image

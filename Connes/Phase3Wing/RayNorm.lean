import Connes.Phase3Wing.LanternSite

/-! Use two phase rotations of the same discrepancy. -/
namespace MIPStar.Connes.Phase3Wing.Ray
open Square Matrix AltPort Phase3Small
open Nine (factor)
noncomputable section
variable {d k : ℕ}

theorem prod {W : M k} (p : IsStarProjection W)
    {a b : ℂ} (h : a*b = a+b) : (1-a • W)*(1-b • W) = 1 := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,p.isIdempotentElem.eq,smul_smul,h,add_smul]
  abel

theorem rotates {W : M k} (p : IsStarProjection W) (a : ℂ)
    (h : star a*a = star a+a) (X : Rect d k) :
    size (X - a • (X*W)) = size X := by
  let v : U k := ⟨1-a • W,by
    constructor
    · rw [star_sub,star_one,star_smul,p.isSelfAdjoint]
      exact prod p h
    · rw [star_sub,star_one,star_smul,p.isSelfAdjoint]
      exact prod p (by rw [mul_comm,h,add_comm])⟩
  rw [← Matrix.mul_smul]
  calc
    _ = size (X*v.val) := by
      change _ = size (X*(1-a • W))
      rw [Matrix.mul_sub,Matrix.mul_one]
    _ = _ := rectHSNorm_mul_unitary _ _ _

theorem half {W : M k} (p : IsStarProjection W) (X : Rect d k) :
    size (X-X*W) ≤ size X := by
  have h : Square.Close (size X) X 0 := by simp [Square.Close]
  have y := h.rproj p.one_sub
  simpa [Square.Close,Matrix.mul_sub] using y

theorem single {W Q : M k} (p : IsStarProjection W) (q : IsStarProjection Q) (X : Rect d k) :
    size (factor • (X*Q)-X*W) ≤ 2*size X := by
  rw [← sub_sub_sub_cancel_left (X*W) (factor • (X*Q)) X]
  apply (size_sub_le _ _).trans
  rw [rotates q _ (by rw [mul_comm,Nine.modulus]; norm_num [factor]; ring)]
  linarith only [half p X]

theorem twice {W Q : M k} (p : IsStarProjection W) (q : IsStarProjection Q) (X : Rect d k) :
    size (factor • (X*Q)-(2:ℂ) • (X*W)) ≤ 2*size X := by
  rw [← sub_sub_sub_cancel_left ((2:ℂ) • (X*W)) (factor • (X*Q)) X]
  apply (size_sub_le _ _).trans
  rw [rotates p _ (by norm_num),rotates q _ (by rw [mul_comm,Nine.modulus]; norm_num [factor]; ring)]
  linarith

#print axioms single
#print axioms twice
end
end MIPStar.Connes.Phase3Wing.Ray

module

public import Connes.WirePaths
public import Connes.GyzInterface

@[expose] public section
/-! CLIP §2. Round a Hermitian mirror of a binary answer to a
projective mirror, with the Frobenius norm of a rectangular state.
No contraction bound is required on the unrounded matrix. -/
namespace MIPStar.Connes.Clip

open ThomGame.Analysis Square Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
noncomputable section

variable {d k : ℕ} {T : Rect d k} {a : ℝ}
  {P H : M d} {R : M k}

theorem cut_squares (h : IsHermitian H) :
    matrixHalfProjection H ≤ (4 : ℝ) • (H*H) ∧
    1-matrixHalfProjection H ≤ (4 : ℝ) • ((1-H)*(1-H)) := by
  have one : cfc (fun _ => (1:ℝ)) H = 1 := by rw [cfc_const_one ℝ H h.isSelfAdjoint]
  have id : cfc (fun x : ℝ => x) H = H := cfc_id' ℝ H h.isSelfAdjoint
  have r (f : ℝ → ℝ) :
      cfc (fun x => 4 * (f x*f x)) H = (4:ℝ) • (cfc f H*cfc f H) := by
    rw [cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _),
      cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
        (H.finite_real_spectrum.continuousOn _)]
  have u := r (fun x => x)
  have v := r (fun x => 1-x)
  rw [id] at u
  rw [cfc_sub _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _),one,id] at v
  have z :
      cfc (fun x => 1 - spectralStep (1/2) x) H = 1 - matrixHalfProjection H := by
    rw [cfc_sub _ _ H (H.finite_real_spectrum.continuousOn _)
      (H.finite_real_spectrum.continuousOn _),one]
    rfl
  rw [← u,← v,← z,matrixHalfProjection]
  constructor
  all_goals
    apply cfc_mono _ (H.finite_real_spectrum.continuousOn _)
      (H.finite_real_spectrum.continuousOn _)
    intro x _
    simp only [spectralStep]
    split <;> nlinarith [sq_nonneg x,sq_nonneg (1-x),sq_nonneg (2*x-1)]

theorem cut_norm (p : IsStarProjection P) (h : IsHermitian H)
    (e : P ≤ (4:ℝ) • (H*H)) (X : Rect d k) :
    size (P*X) ≤ 2 * size (H*X) := by
  have g := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr e)).conjTranspose_mul_mul_same X
  have f := matrixTraceReal_nonneg 1 g.nonneg
  have t (A : M d) (ha : IsHermitian A) :
      matrixTraceReal 1 (Xᴴ * (A*A) * X) = size (A*X)^2 := by
    rw [size,← matrixTraceReal_gram,conjTranspose_mul,ha.eq]
    simp only [Matrix.mul_assoc]
  have z := t _ p.isSelfAdjoint.isHermitian
  rw [p.isIdempotentElem.eq] at z
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    matrixTraceReal_sub,matrixTraceReal_real_smul,t _ h,z] at f
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _)
    (mul_nonneg (by norm_num) (rectHSNorm_nonneg _ _))).mp
  rw [mul_pow]
  norm_num
  exact sub_nonneg.mp f

theorem round_mirror (h : IsHermitian H) (r : IsStarProjection R)
    (e : Square.Close a (H*T) (T*R)) :
    Square.Close (4*a) (matrixHalfProjection H*T) (T*R) := by
  obtain ⟨u,v⟩ := cut_squares h
  have p := matrixHalfProjection_isStarProjection H
  have f := e.rproj r.one_sub
  rw [Matrix.mul_assoc,Matrix.mul_assoc,show R*(1-R) = 0 by
    rw [mul_sub,mul_one,r.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at f
  have g := (Trit.compl e).rproj r
  rw [Matrix.mul_assoc,Matrix.mul_assoc,show (1-R)*R = 0 by
    rw [sub_mul,one_mul,r.isIdempotentElem.eq,sub_self],Matrix.mul_zero] at g
  have i := (cut_norm p h u (T*(1-R))).trans
    (mul_le_mul_of_nonneg_left (Wire.of_zero f) (by norm_num))
  have j := (cut_norm p.one_sub (show IsHermitian (1-H) by
    rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.eq]) v (T*R)).trans
    (mul_le_mul_of_nonneg_left (Wire.of_zero g) (by norm_num))
  rw [Square.Close,show matrixHalfProjection H*T-T*R =
    matrixHalfProjection H*(T*(1-R))-(1-matrixHalfProjection H)*(T*R) by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul]
      abel]
  exact (size_sub_le _ _).trans ((add_le_add i j).trans (by linarith))

#print axioms round_mirror

end
end MIPStar.Connes.Clip

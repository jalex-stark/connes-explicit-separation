module

public import Connes.Cross.Calc
public import Connes.GyzInterface

@[expose] public section
/-! Two compatible partial readings on the rectangular vector can be compared
even when the tested binary projection has no known mirror. The trace estimate
keeps the loss linear by testing the error against the product being bounded. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square
noncomputable section
variable {d k : ℕ} {P R A B Q D : M k} {a : ℝ}

theorem left_le {X : Rect k d} (p : IsStarProjection P) : size (P*X) ≤ size X := by
  have t := (Wire.at_zero (le_refl (size X))).lproj p
  rw [Matrix.mul_zero] at t
  exact Wire.of_zero t

theorem right_le {X : Rect d k} (p : IsStarProjection P) : size (X*P) ≤ size X := by
  have t := (Wire.at_zero (le_refl (size X))).rproj p
  rw [Matrix.zero_mul] at t
  exact Wire.of_zero t

theorem cross_bound (A B : M k) :
    matrixTraceReal 1 (A * B) ≤ size A ^ 2 / 8 + 2 * size B ^ 2 := by
  have h := sq_nonneg (size (Aᴴ - ((4:ℝ) • B)))
  rw [size, ← matrixTraceReal_gram, conjTranspose_sub,conjTranspose_conjTranspose,
    conjTranspose_smul,star_trivial,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    matrixTraceReal_sub,matrixTraceReal_sub,matrixTraceReal_sub,
    matrixTraceReal_real_smul,matrixTraceReal_real_smul,matrixTraceReal_real_smul,
    matrixTraceReal_real_smul,matrixTraceReal_gram,matrixTraceReal_mul_comm 1 A Aᴴ,
    matrixTraceReal_gram] at h
  have e : matrixTraceReal 1 (Bᴴ*Aᴴ) = matrixTraceReal 1 (A*B) := by
    rw [← conjTranspose_mul,matrixTraceReal,matrixTraceReal,trace_conjTranspose]
    simp
  rw [e] at h
  unfold size
  linarith

/-- A projection Q, tested only on P and R, separates their supports on D. -/
theorem overlap (p : IsStarProjection P) (r : IsStarProjection R)
    (h : IsHermitian D) (n : 0 ≤ a)
    (cp : Square.Close a (D*P) (P*D)) (cr : Square.Close a (D*R) (R*D))
    (u : size (D*P*(1-Q)) ≤ a) (v : size (Q*(R*D)) ≤ a) :
    size (P*(R*D)) ≤ 6*a := by
  let W := P*(R*D)
  let B := D*R*P
  have adj : Wᴴ = B := by
    rw [show W = P*(R*D) from rfl,conjTranspose_mul,conjTranspose_mul,h.eq,
      p.isSelfAdjoint.isHermitian.eq,r.isSelfAdjoint.isHermitian.eq]
  have eq : size B = size W := by rw [← adj,size,rectHSNorm_conjTranspose]
  have c : size (B-R*P*D) ≤ a+a := by
    have b := cr.rproj p
    have t := cp.lproj r
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at t
    exact b.trans t
  have i : size (P*((1-Q)*(R*D))) ≤ size W+a := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
    exact (size_sub_le _ _).trans (add_le_add le_rfl ((left_le p).trans v))
  have j : matrixTraceReal 1 (Wᴴ*W) =
      matrixTraceReal 1 (B*(P*(Q*(R*D)))) +
      matrixTraceReal 1 ((P*((1-Q)*(R*D)))*(B-R*P*D)) +
      matrixTraceReal 1 ((R*B)*(D*P*(1-Q))) := by
    have e : R*P*D * (P*((1-Q)*(R*D))) =
        (R*P*(D*P*(1-Q)))*(R*D) := by simp only [Matrix.mul_assoc]
    have t : matrixTraceReal 1 (R*P*D * (P*((1-Q)*(R*D)))) =
        matrixTraceReal 1 ((R*B)*(D*P*(1-Q))) := by
      rw [e,matrixTraceReal_mul_comm]
      simp only [B,Matrix.mul_assoc]
    rw [← t,matrixTraceReal_mul_comm 1 _ (B-R*P*D),Matrix.sub_mul,matrixTraceReal_sub,
      ← add_sub_assoc,sub_add_cancel,← matrixTraceReal_add,← Matrix.mul_add,
      ← Matrix.mul_add,← Matrix.add_mul,add_sub_cancel,Matrix.one_mul,adj]
  rw [matrixTraceReal_gram] at j
  have b₁ := cross_bound B (P*(Q*(R*D)))
  have b₂ := cross_bound (P*((1-Q)*(R*D))) (B-R*P*D)
  have b₃ := cross_bound (R*B) (D*P*(1-Q))
  rw [eq] at b₁
  have s₁ := pow_le_pow_left₀ (rectHSNorm_nonneg 1 _) ((left_le p).trans v) 2
  have s₂ := pow_le_pow_left₀ (rectHSNorm_nonneg 1 _) i 2
  have s₃ := pow_le_pow_left₀ (rectHSNorm_nonneg 1 _) c 2
  have s₄ := pow_le_pow_left₀ (rectHSNorm_nonneg 1 _) ((left_le r).trans eq.le) 2
  have s₅ := pow_le_pow_left₀ (rectHSNorm_nonneg 1 _) u 2
  change size W ^ 2 = _ at j
  change size W ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [b₁,b₂,b₃,s₁,s₂,s₃,s₄,s₅,j,sq_nonneg (size W-a)]

#print axioms overlap
end
end MIPStar.Connes.Prism

module

public import Connes.ResetSigned
public import Connes.GyzInterface

@[expose] public section
/-! RESET §2. Lift the finite scalar average to an arbitrary corner.
The lift also works on the zero projection. -/
namespace MIPStar.Connes.Reset

open Matrix Finset ThomGame.Analysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {m : ℕ} {E : CMatrix m}

/-- A finite family of corner unitaries with scalar second moment. -/
structure Pool (E : CMatrix m) where
  Ω : Type
  [ft : Fintype Ω]
  [ne : Nonempty Ω]
  V : Ω → CMatrix m
  left : ∀ s, E * V s = V s
  right : ∀ s, V s * E = V s
  init : ∀ s, (V s)ᴴ * V s = E
  last : ∀ s, V s * (V s)ᴴ = E
  mean : ∀ P : CMatrix m, Pᴴ = P → ∃ c : ℝ, (∑ s, (V s)ᴴ * P * V s) = c • E

attribute [instance] Pool.ft Pool.ne

def pool (e : IsStarProjection E) : Pool E := by
  classical
  let F := matrixProjectionFrame e
  have hi : Fᴴ*F = 1 := matrixProjectionFrame_initial e
  have hf : F*Fᴴ = E := matrixProjectionFrame_final e
  let Ω := Signs {i // e.isSelfAdjoint.isHermitian.eigenvalues i ≠ 0}
  let V (s : Ω) := matrixFrameLift F (shuffle s)
  have eq : matrixFrameLift F 1 = E := (matrixFrameLift_one F).trans hf
  refine ⟨Ω,V,?_,?_,?_,?_,?_⟩
  · intro s
    rw [← eq]
    unfold V
    rw [matrixFrameLift_mul hi,Matrix.one_mul]
  · intro s
    rw [← eq]
    unfold V
    rw [matrixFrameLift_mul hi,Matrix.mul_one]
  · intro s
    unfold V
    rw [matrixFrameLift_star,matrixFrameLift_mul hi,initial,eq]
  · intro s
    unfold V
    rw [matrixFrameLift_star,matrixFrameLift_mul hi,final,eq]
  · intro P h
    have herm : (Fᴴ*P*F)ᴴ = Fᴴ*P*F := by
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,h,Matrix.mul_assoc]
    obtain ⟨c,hc⟩ := scalar herm
    refine ⟨c,?_⟩
    have l (s : Ω) : (V s)ᴴ * P * V s =
        F * ((shuffle s)ᴴ * (Fᴴ*P*F) * shuffle s) * Fᴴ := by
      simp only [V,matrixFrameLift,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    simp only [l,← Matrix.sum_mul,← Matrix.mul_sum]
    change F * mixed (Fᴴ * P * F) * Fᴴ = _
    rw [hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hf]

/-- A local sign family spends at most half its energy on any
subprojection of at most half the block rank. -/
theorem Pool.half (F : Pool E) (e : IsStarProjection E) {P : CMatrix m}
    (p : IsStarProjection P) (pe : P*E = P) (r : 2*P.rank ≤ E.rank)
    (Y : CMatrix m) (y : E*Y = Y) :
    2 * (∑ s, hsNorm (P*F.V s*Y)^2) ≤ Fintype.card F.Ω * hsNorm Y^2 := by
  obtain ⟨c,hc⟩ := F.mean P p.isSelfAdjoint.isHermitian.eq
  by_cases z : E = 0
  · rw [z,Matrix.zero_mul] at y
    simp [← y]
  have rel : (Fintype.card F.Ω : ℝ) * P.rank = c * E.rank := by
    have j := congrArg (matrixTraceReal 1) hc
    have f (s : F.Ω) : matrixTraceReal 1 ((F.V s)ᴴ * P * F.V s) = matrixTraceReal 1 P := by
      rw [Matrix.mul_assoc,matrixTraceReal_mul_comm,Matrix.mul_assoc,F.last,pe]
    simpa only [matrixTraceReal_real_smul,matrixTraceReal_sum,f,sum_const,card_univ,
      nsmul_eq_mul,matrixTraceReal_projection_rank 1 p,matrixTraceReal_projection_rank 1 e,
      Nat.cast_one,div_one] using j
  have hy : 2*c ≤ Fintype.card F.Ω := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (matrixProjection_rank_pos e z) : 0 < (E.rank:ℝ))
    rw [mul_assoc,← rel,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast r) (Nat.cast_nonneg _)
  have f (s : F.Ω) : hsNorm (P*F.V s*Y)^2 =
      matrixTraceReal m (Yᴴ*((F.V s)ᴴ*P*F.V s)*Y) := by
    change rectHSNorm m _ ^ 2 = _
    rw [← matrixTraceReal_gram,conjTranspose_mul,conjTranspose_mul,p.isSelfAdjoint.isHermitian.eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P P,p.isIdempotentElem.eq]
  simp only [f,← matrixTraceReal_sum,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,y,matrixTraceReal_real_smul,
    matrixTraceReal_gram,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)

#print axioms Pool.half
end
end MIPStar.Connes.Reset

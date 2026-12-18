module

public import Connes.JointTest.Select
public import Connes.GyzInterface

@[expose] public section
/-!
# Loss against one quarter of a projection

In the variational formula for the positive-part trace, split the
test into four blocks for the new projection F. The cross term sees
only the product (1−F)(1−Q)F and the leakage (1−L)F. The lost trace
against 1−Q absorbs the former.
-/
namespace MIPStar.Connes.TracePot
open ThomGame.Analysis Survey
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} [NeZero d] {F L Q : CMatrix d}

omit [NeZero d] in
theorem blocks (hf : IsStarProjection F) (hl : IsStarProjection L)
    (hq : IsStarProjection Q) :
    (normalizedTrace (F*L*F*Q)).re + 2*(normalizedTrace (F*L*(1-F)*Q)).re ≤
      (normalizedTrace (L*Q)).re := by
  have hp := star_left_conjugate_nonneg hl.nonneg (1-F)
  rw [hf.one_sub.isSelfAdjoint.star_eq] at hp
  have hn := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hp hq.nonneg)).1
  have ht : (normalizedTrace ((1-F)*L*F*Q)).re =
      (normalizedTrace (F*L*(1-F)*Q)).re := by
    rw [←Complex.conj_re (normalizedTrace ((1-F)*L*F*Q)),← Complex.star_def,
      ← normalizedTrace_star,star_mul,star_mul,star_mul,hq.isSelfAdjoint.star_eq,
      hf.isSelfAdjoint.star_eq,hl.isSelfAdjoint.star_eq,hf.one_sub.isSelfAdjoint.star_eq,
      normalizedTrace_mul_comm Q]
    simp only [mul_assoc]
  have he : L*Q = F*L*F*Q + F*L*(1-F)*Q + (1-F)*L*F*Q + (1-F)*L*(1-F)*Q := by
    noncomm_ring
  rw [he,normalizedTrace_add,normalizedTrace_add,normalizedTrace_add,
    Complex.add_re,Complex.add_re,Complex.add_re,ht]
  linarith only [hn]

omit [NeZero d] in
theorem diagonal (hf : IsStarProjection F) (hl : IsStarProjection L)
    (hq : IsStarProjection Q) :
    (normalizedTrace (F*Q)).re - (normalizedTrace ((1-L)*F)).re ≤
      (normalizedTrace (F*L*F*Q)).re := by
  have hp := star_left_conjugate_nonneg hl.one_sub.nonneg F
  rw [hf.isSelfAdjoint.star_eq] at hp
  have ht := normalizedTrace_mul_re_mono hp hq.le_one
  rw [mul_one,normalizedTrace_projection_sandwich hf.isIdempotentElem.eq,
    normalizedTrace_mul_comm F,mul_sub,mul_one,sub_mul,hf.isIdempotentElem.eq,sub_mul,
    normalizedTrace_sub,Complex.sub_re] at ht
  linarith only [ht]

theorem cross (hf : IsStarProjection F) (hl : IsStarProjection L)
    :
    -((normalizedTrace (F*L*(1-F)*Q)).re) ≤
      hsNorm ((1-L)*F) * hsNorm ((1-Q)*F) := by
  let X := (1-L)*F
  let Y := (1-F)*((1-Q)*F)
  have he : (normalizedTrace (star X * Y)).re =
      (normalizedTrace (F*L*(1-F)*Q)).re := by
    unfold X Y
    rw [star_mul,hl.one_sub.isSelfAdjoint.star_eq,hf.isSelfAdjoint.star_eq,
      ← mul_assoc,←mul_assoc,mul_assoc F (1-L),mul_assoc F,
      normalizedTrace_projection_sandwich hf.isIdempotentElem.eq,← mul_assoc F,← mul_assoc F]
    have hz : F*(1-F) = 0 := by rw [mul_sub,mul_one,hf.isIdempotentElem.eq,sub_self]
    have ht : normalizedTrace (F*L*(1-F)) = 0 := by
      rw [normalizedTrace_mul_comm,← mul_assoc (1-F),
        sub_mul,one_mul,hf.isIdempotentElem.eq,sub_self,zero_mul]
      simp [normalizedTrace]
    have normalizedTrace_neg (A : CMatrix d) : normalizedTrace (-A) = - normalizedTrace A := by
      simp [normalizedTrace,neg_div]
    rw [mul_sub F,mul_one,sub_mul,hz,mul_sub,zero_sub,mul_one,neg_mul,
      normalizedTrace_sub,normalizedTrace_neg,normalizedTrace_neg,ht]
    simp
  rw [← he]
  exact ((neg_le_abs _).trans (abs_normalizedTrace_pairing_re_le X Y)).trans
    (mul_le_mul_of_nonneg_left (hsNorm_projection_mul_le hf.one_sub _) (hsNorm_nonneg _))

theorem projection (hf : IsStarProjection F) (hl : IsStarProjection L) :
    (normalizedTrace (F-(1/4:ℝ) • L)⁺).re ≤
      3/4*(normalizedTrace F).re + 1/3*(normalizedTrace ((1-L)*F)).re := by
  have ha := hf.isSelfAdjoint.sub
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) hl.nonneg).isSelfAdjoint
  obtain ⟨Q,hq,he,_⟩ := normalizedTrace_posPart_variational ha
  have ht := sq_nonneg (hsNorm ((1-L)*F) - 3*hsNorm ((1-Q)*F))
  rw [sub_sq,mul_pow,product_sq hl.one_sub hf,product_sq hq.one_sub hf,
    show (normalizedTrace ((1-Q)*F)).re = (normalizedTrace F).re -
      (normalizedTrace (F*Q)).re from by
      rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re,normalizedTrace_mul_comm Q F]] at ht
  rw [← he,sub_mul,smul_mul_assoc,normalizedTrace_sub,Complex.sub_re,normalizedTrace_real_smul]
  linarith only [blocks hf hl hq,diagonal hf hl hq,cross (Q:=Q) hf hl,ht]

end
end MIPStar.Connes.TracePot

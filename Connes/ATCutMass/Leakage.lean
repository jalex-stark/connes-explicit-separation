module

public import Connes.TracePot.Projection

@[expose] public section
/-!
# Directional leakage

Write a and b for the two traces lost between p and F.
The off-diagonal cost admits a bound in terms of either loss.
Only their sum appears in the final comparison.
-/
namespace MIPStar.Connes.ATCutMass

open ThomGame.Analysis Survey
open TracePot (blocks diagonal cross)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d : ℕ} [NeZero d] {L p F : CMatrix d}

theorem via_input (hp : IsStarProjection p) (hf : IsStarProjection F)
    (hl : IsStarProjection L) :
    (normalizedTrace ((1-L)*F)).re ≤ 3/2*(normalizedTrace ((1-L)*p)).re +
      (normalizedTrace ((1-p)*F)).re + 2*(normalizedTrace ((1-F)*p)).re := by
  have h := sq_nonneg (hsNorm ((1-L)*p) - 2*hsNorm ((1-F)*p))
  rw [sub_sq,mul_pow,product_sq hl.one_sub hp,product_sq hf.one_sub hp] at h
  rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re]
  conv_rhs => lhs; rhs; rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re]
  linarith only [h,cross (Q:=F) hp hl,blocks hp hl hf,diagonal hp hl hf]

omit [NeZero d] in
theorem via_output (hp : IsStarProjection p) (hf : IsStarProjection F)
    (hl : IsStarProjection L) :
    (normalizedTrace ((1-L)*F)).re ≤ 3/2*(normalizedTrace ((1-L)*p)).re +
      3*(normalizedTrace ((1-p)*F)).re := by
  have h : hsNorm ((1-L)*F) ≤ hsNorm ((1-L)*p) + hsNorm ((1-p)*F) := by
    have ht := hsNorm_add_le ((1-L)*p*F) ((1-L)*((1-p)*F))
    rw [show (1-L)*p*F + (1-L)*((1-p)*F) = (1-L)*F by noncomm_ring] at ht
    exact ht.trans (add_le_add (hsNorm_mul_projection_le _ hf)
      (hsNorm_projection_mul_le hl.one_sub _))
  have ht := pow_le_pow_left₀ (hsNorm_nonneg _) h 2
  rw [←product_sq hl.one_sub hf,←product_sq hl.one_sub hp,←product_sq hp.one_sub hf]
  linarith only [ht,sq_nonneg (hsNorm ((1-L)*p)-2*hsNorm ((1-p)*F))]

theorem leakage (hp : IsStarProjection p) (hf : IsStarProjection F)
    (hl : IsStarProjection L)
    (h : (normalizedTrace ((1-L)*p)).re ≤ 9/128*(normalizedTrace p).re)
    (e : hsNorm (F-p)^2 ≤ 9/256*(normalizedTrace p).re) :
    (normalizedTrace ((1-L)*F)).re ≤ 81/512*(normalizedTrace F).re := by
  have ha := via_input hp hf hl
  have hb := via_output hp hf hl
  rw [hsNorm_sub_sq_selfAdjoint hf.isSelfAdjoint hp.isSelfAdjoint,hf.isIdempotentElem.eq,
    hp.isIdempotentElem.eq] at e
  have ht : (normalizedTrace ((1-p)*F)).re = (normalizedTrace F).re -
      (normalizedTrace (F*p)).re := by
    rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re,normalizedTrace_mul_comm p F]
  have ht' : (normalizedTrace ((1-F)*p)).re = (normalizedTrace p).re -
      (normalizedTrace (F*p)).re := by
    rw [sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re]
  linarith only [ha,hb,h,e,ht,ht']

end
end MIPStar.Connes.ATCutMass

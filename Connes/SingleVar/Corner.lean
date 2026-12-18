module

public import Connes.FreshGap.Retrieval
public import Connes.UnitBill.Double

@[expose] public section
/-!
# Charge a missing corner by one variance

For a positive self-adjoint trace channel Φ with normalized trace fixed,
project the diagonal comparison onto the same corner as its input X.
The discarded complement appears once on each side of the inequality.
-/
namespace MIPStar.Connes.SingleVar

open ThomGame.Analysis
open Refine (Channel cap cap_pos diagonal_bound)
open Ramp (twice)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {D P X : CMatrix d} (c : Channel U β)

theorem supported (D : CMatrix d) (s : ℝ) : matrixSpectralCut D s * cap D s = cap D s := by
  unfold cap matrixSpectralCut
  rw [←cfc_mul _ _ D (D.finite_real_spectrum.continuousOn _) (D.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases h : s ≤ x
  · simp [spectralStep,h]
  simp [spectralStep,h,max_eq_right (sub_nonpos.mpr (not_le.mp h).le)]

theorem trace_corner (hp : IsStarProjection P) (hx : IsSelfAdjoint X)
    (h : P*X = X) (Y : CMatrix d) :
    normalizedTrace (X*(P*Y*P)) = normalizedTrace (X*Y) := by
  have ht := congrArg star h
  rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq,hx.star_eq] at ht
  rw [←mul_assoc,←mul_assoc,ht,normalizedTrace_mul_comm _ P,←mul_assoc,h]

theorem major (hp : IsStarProjection P) (hx : IsSelfAdjoint X) (h : P*X = X) (x : ℝ) :
    x^2 • (P * twice c (1-P) * P) ≤
      P * twice c (X*X) * P - (2*x) • (P * twice c X * P) + x^2 • (1:CMatrix d) := by
  have ht := congrArg star h
  rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq,hx.star_eq] at ht
  have hb : 0 ≤ X*X-(2*x) • X+x^2 • P := by
    have he := star_mul_self_nonneg (X-x • P)
    rw [star_sub,hx.star_eq,star_smul,hp.isSelfAdjoint.star_eq,star_trivial,
      sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      h,ht,hp.isIdempotentElem.eq,smul_smul] at he
    convert he using 1
    module
  have hk := FineCut.sandwich_pos hp (c.symm_pos (c.symm_pos hb))
  unfold twice
  rw [map_sub,c.symm_one,map_sub,c.symm_one,mul_sub,mul_one,sub_mul,hp.isIdempotentElem.eq,
    smul_sub]
  rw [←Complex.coe_smul,←Complex.coe_smul] at hk
  simp only [map_add,map_sub,map_smul] at hk
  simp only [Complex.coe_smul,mul_add,mul_sub,add_mul,sub_mul,
    mul_smul_comm,smul_mul_assoc] at hk
  have he := smul_le_smul_of_nonneg_left hp.le_one (sq_nonneg x)
  apply sub_nonneg.mp
  convert add_nonneg hk (sub_nonneg.mpr he) using 1
  abel

theorem corner (hp : IsStarProjection P) (hx : IsSelfAdjoint X) (h : P*X = X) :
    (normalizedTrace (X*X * twice c (1-P))).re ≤
      (normalizedTrace (X*X)).re - (normalizedTrace (X*twice c X)).re := by
  have hl := diagonal_bound (A:=P*twice c (X*X)*P) (B:=P*twice c X*P)
    (Y:=P*twice c (1-P)*P) hx.isHermitian (fun x => x^2) (major c hp hx h)
  have hh : IsSelfAdjoint (X*X) := by
    change star (X*X) = _
    rw [StarMul.star_mul,hx.star_eq]
  rw [cfc_pow (fun x : ℝ => x) 2 X (X.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ X hx,sq,trace_corner hp hh (by rw [←mul_assoc,h]),trace_corner hp hx h,
    normalizedTrace_mul_comm _ P,←mul_assoc,hp.isIdempotentElem.eq] at hl
  have ht : normalizedTrace (X*X*twice c (1-P)) =
      normalizedTrace (X*X) - normalizedTrace (P*twice c (X*X)) := by
    rw [twice,twice,c.symm_flip (X*X),normalizedTrace_mul_comm (c.symm (1-P)),c.symm_flip (c.symm (X*X)),sub_mul,one_mul,
      normalizedTrace_sub,c.symm_trace,c.symm_trace]
  rw [ht,Complex.sub_re] at hl ⊢
  linarith only [hl]

end
end MIPStar.Connes.SingleVar

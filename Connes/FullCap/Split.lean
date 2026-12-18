module

public import Connes.Quota.Cap

@[expose] public section
/-!
Reuse the high component of the capped charge for the cost of
compressing the test. The low component alone pays the original
functional. This sharpens Charge.Compress and Charge.Cap.
-/
namespace MIPStar.Connes.FullCap
open ThomGame.Analysis Charge
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {m : ℕ} {A X : CMatrix m}

theorem split_cap (ha : 0 ≤ A) :
    (1-high A) * A * (1-high A) + high A = cap A := by
  have h (x : ℝ) (_ : x ∈ spectrum ℝ A) :
      (1-spectralStep 1 x)*x*(1-spectralStep 1 x) + spectralStep 1 x = min x 1 := by
    by_cases he : 1 ≤ x
    · simp [spectralStep,he]
    simp [spectralStep,he,min_eq_left (not_le.mp he).le]
  have he := cfc_congr (a := A) h
  rw [cfc_add A _ _ (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_sub _ _ A (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
    cfc_const (1:ℝ) A ha.isSelfAdjoint,map_one,cfc_id' ℝ A ha.isSelfAdjoint] at he
  exact he

theorem pair (ha : 0 ≤ A) (hx : 0 ≤ X) :
    let Y := (1-high A)*X*(1-high A)
    (normalizedTrace (A * (Y*Y))).re + 1/2*hsNorm (X-Y)^2 ≤
      (normalizedTrace (cap A * (X*X))).re := by
  intro Y
  let R := 1-high A
  have hr := (high_proj ha).one_sub
  have he : normalizedTrace (A * (R*X*R*(R*X*R))) =
      normalizedTrace ((R*A*R) * (X*R*X)) := by
    rw [←mul_assoc (R*X*R) (R*X),←mul_assoc A,normalizedTrace_mul_comm _ R]
    simp only [←mul_assoc]
    rw [mul_assoc _ R R,hr.isIdempotentElem.eq]
  have ht := star_left_conjugate_le_conjugate hr.le_one X
  rw [hx.isSelfAdjoint.star_eq,mul_one] at ht
  have hh := normalizedTrace_mul_re_mono (FineCut.sandwich_pos hr ha) ht
  have hd := Charge.distance (high_proj ha).one_sub hx
  rw [sub_sub_cancel] at hd
  unfold Y
  rw [he,←split_cap ha,add_mul,normalizedTrace_add,Complex.add_re]
  linarith only [hd,hh]

end MIPStar.Connes.FullCap

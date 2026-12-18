import scratch.connes.CrownEnergy
import scratch.connes.AltPort.MatrixResolventDifferenceBounds
import scratch.connes.AltPort.MatrixResolventSpectralRounding

/-! Charge a relation x = y to a positive matrix by the linear functional
tr((x−y)ᴴ(x−y)X). On a projection this is the squared right-weighted
error, and on any positive contraction it dominates the squared error. -/

namespace MIPStar.Connes.Weighted

open AltPort Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
variable {d : ℕ}

def price (x y : UnitaryMatrix d) : CMatrix d →ₗ[ℝ] ℝ where
  toFun X := (normalizedTrace (star (x.val - y.val) * (x.val - y.val) * X)).re
  map_add' X Y := by rw [mul_add, normalizedTrace_add, Complex.add_re]
  map_smul' r X := by rw [mul_smul_comm, normalizedTrace_real_smul]; rfl

variable {X Y : CMatrix d} (x y : UnitaryMatrix d)

theorem price_mono (h : X ≤ Y) : price x y X ≤ price x y Y :=
  normalizedTrace_mul_re_mono (star_mul_self_nonneg _) h

theorem price_nonneg (h : 0 ≤ X) : 0 ≤ price x y X := by
  simpa only [map_zero] using price_mono x y h

theorem price_star (X : CMatrix d) :
    price x y (X * star X) = hsNorm ((x.val - y.val) * X) ^ 2 := by
  let Z := x.val - y.val
  change (normalizedTrace (star Z * Z * (X * star X))).re = _
  rw [← mul_assoc, normalizedTrace_mul_comm, ← mul_assoc, ← mul_assoc,
    ← star_mul, mul_assoc, normalizedTrace_gram, Complex.ofReal_re]

theorem price_sq (hx : IsSelfAdjoint X) :
    price x y (X^2) = hsNorm ((x.val - y.val) * X)^2 := by
  simpa only [hx.star_eq, pow_two] using price_star x y X

theorem positive_sq_le (hx : 0 ≤ X) (hu : X ≤ 1) : X^2 ≤ X := by
  have hc : Commute X (1-X) := (Commute.one_right _).sub_right (Commute.refl _)
  have hn := Commute.mul_nonneg hx (sub_nonneg.mpr hu) hc
  rwa [mul_sub, mul_one, ← pow_two, sub_nonneg] at hn

theorem sq_le_price (hx : 0 ≤ X) (hu : X ≤ 1) :
    hsNorm ((x.val - y.val) * X)^2 ≤ price x y X := by
  rw [← price_sq x y hx.isSelfAdjoint]
  exact price_mono _ _ (positive_sq_le hx hu)

theorem price_act (a : UnitaryMatrix d) (X : CMatrix d) :
    price x y (act a X) = price (x*a) (y*a) X := by
  let Z := x.val - y.val
  change (normalizedTrace (star Z * Z * (a.val * X * star a.val))).re =
    (normalizedTrace (star (x.val*a.val - y.val*a.val) * (x.val*a.val - y.val*a.val) * X)).re
  rw [← sub_mul, star_mul, ← mul_assoc (star Z * Z), normalizedTrace_mul_comm]
  simp only [Z, mul_assoc]

theorem weighted_conjugate (hx : IsSelfAdjoint X) :
    hsNorm (act x X - act y X) ≤ 2 * hsNorm ((x.val - y.val) * X) := by
  change hsNorm (x.val * X * (x⁻¹).val - y.val * X * (y⁻¹).val) ≤ _
  apply (triangle _ (x.val * X * (y⁻¹).val) _).trans
  rw [← mul_sub, mul_assoc, hsNorm_unitary_mul, ← sub_mul, ← sub_mul,
    hsNorm_mul_unitary, two_mul]
  change hsNorm (X * (star x.val - star y.val)) + _ ≤ _
  have he : X * (star x.val - star y.val) = star ((x.val - y.val) * X) := by
    rw [star_mul, hx.star_eq, star_sub]
  rw [he, Matrix.star_eq_conjTranspose, hsNorm_conjTranspose]

#print axioms price_act
#print axioms sq_le_price
#print axioms weighted_conjugate

end
end MIPStar.Connes.Weighted

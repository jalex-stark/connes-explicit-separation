module

public import scratch.connes.Refine.Variance

/-! Add the variance inequality over an arbitrary family whose sum is
bounded in operator norm. The mixed term is estimated before rescaling,
so that the additive error stays quadratic in the channel tolerance. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {r b : ℝ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem energy_scale (U : Fin h → UnitaryMatrix d) (hr : 0 < r) (X : CMatrix d) :
    matrixCoordinateEnergy U (r • X) = r^2 * matrixCoordinateEnergy U X := by
  unfold matrixCoordinateEnergy
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hsNorm_real_smul, abs_of_pos hr, mul_pow]

namespace Channel

variable (a : Channel U b)

theorem variance_scale (r : ℝ) (X : CMatrix d) :
    a.variance (r • X) = r^2 * a.variance X := by
  have h : a.symm (r • X) = r • a.symm X := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  rw [variance, variance, h]
  simp only [smul_mul_assoc, mul_smul_comm, normalizedTrace_real_smul]
  ring

theorem variance_nonneg {p : CMatrix d} (hp : IsStarProjection p) :
    0 ≤ a.variance p := by
  have he := normalizedTrace_mul_re_mono hp.nonneg (a.symm_le_one hp.le_one)
  rw [mul_one] at he
  rwa [variance, hp.isIdempotentElem.eq, sub_nonneg]

variable [NeZero d]

private theorem variance_unit (X : ι → CMatrix d) (hp : ∀ i, 0 ≤ X i)
    (hx : (∑ i, X i) ≤ 1) :
    (∑ i, a.variance (X i)) ≤ 2*1024^2 * (∑ i, matrixCoordinateEnergy U (X i)) +
      1/128 * (∑ i, hsNorm (X i)^2) + (2+128*1025^2)*b^2 := by
  have hi (i : ι) : a.variance (X i) ≤ hsNorm (X i - a.F (X i))^2 +
      (1/128 * hsNorm (X i)^2 + 128 * hsNorm (a.F (X i) - a.F (a.F (X i)))^2) := by
    have h := a.variance_le (hp i)
    linarith only [h, sq_nonneg (hsNorm (X i) - 128 * hsNorm (a.F (X i) - a.F (a.F (X i))))]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  have he := (Real.sqrt_le_iff.mp (a.idempotence_sum X hp hx)).2
  linarith only [ht, he, a.distance_sum X hp hx]

theorem variance_scaled (P : ι → CMatrix d) (hp : ∀ i, IsStarProjection (P i)) (hr : 0 < r)
    (hx : (∑ i, P i) ≤ r • (1 : CMatrix d)) :
    (∑ i, a.variance (P i)) ≤ 2*1024^2 * (∑ i, matrixCoordinateEnergy U (P i)) +
      1/128 * (∑ i, (normalizedTrace (P i)).re) + (2+128*1025^2)*(r*b)^2 := by
  let X := fun i => r⁻¹ • P i
  have hX : (∑ i, X i) ≤ 1 := by
    have ht := smul_le_smul_of_nonneg_left hx (inv_nonneg.mpr hr.le)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, Finset.smul_sum] at ht
    exact ht
  have ht := a.variance_unit X (fun i => smul_nonneg (inv_nonneg.mpr hr.le) (hp i).nonneg) hX
  simp only [X, a.variance_scale, energy_scale U (inv_pos.mpr hr), hsNorm_real_smul,
    abs_of_pos (inv_pos.mpr hr), mul_pow, SmoothCover.proj_trace (hp _), ← Finset.mul_sum] at ht
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hr))
  refine ht.trans_eq ?_
  field_simp

end Channel

end MIPStar.Connes.Refine

module

public import scratch.connes.AltPort.MatrixResolventIntegratedBound
public import scratch.connes.AltPort.MatrixResolventSpectralRounding
public import scratch.connes.AltPort.MatrixScalarCornerMass

/-!
# Testing an increment against its commutator

Let U be self-adjoint and E skew-adjoint. For a derivative of the form
PP*, test its commutator against E, subtracting half the cost of EP.
This gives an upper bound by the square of the commutator with P.
On the full positive contraction D, choosing E = UD−DU gives a matching
lower bound. Thus we can use the entire interval instead of extracting
an endpoint.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open AltPort
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d : ℕ} {U E P D : CMatrix d}

noncomputable def test (U E X : CMatrix d) : ℝ :=
  (normalizedTrace (star E * (U*X-X*U))).re -
    (1/2) * (normalizedTrace (star E * E * X)).re

theorem test_smul (r : ℝ) (U E X : CMatrix d) :
    test U E (r • X) = r * test U E X := by
  unfold test
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, mul_smul_comm,
    normalizedTrace_real_smul, normalizedTrace_real_smul]
  ring

theorem test_sub (U E X Y : CMatrix d) :
    test U E (X-Y) = test U E X - test U E Y := by
  unfold test
  simp only [mul_sub, sub_mul, normalizedTrace_sub, Complex.sub_re]
  ring

theorem test_neg (U E X : CMatrix d) : test U E (-X) = -test U E X := by
  simpa only [neg_one_smul, neg_one_mul] using test_smul (-1) U E X

theorem test_lower (U : CMatrix d) (hD : D ≤ 1) :
    (1/2) * hsNorm (U*D-D*U) ^ 2 ≤ test U (U*D-D*U) D := by
  let E := U*D-D*U
  have h := normalizedTrace_mul_re_mono (star_mul_self_nonneg E) hD
  rw [mul_one, normalizedTrace_gram, Complex.ofReal_re] at h
  change (1/2) * hsNorm E ^ 2 ≤ (normalizedTrace (star E * E)).re - _
  rw [normalizedTrace_gram, Complex.ofReal_re]
  linarith only [h]

private theorem skew_pair (hE : star E = -E) (P C : CMatrix d) :
    (normalizedTrace (star E * (C * star P - P * star C))).re =
      2 * (normalizedTrace (star (E * P) * C)).re := by
  have a : normalizedTrace (star E * (C * star P)) =
      normalizedTrace (star (E * P) * C) := by
    rw [← mul_assoc, normalizedTrace_mul_comm, star_mul, mul_assoc]
  have b : normalizedTrace (star E * (P * star C)) =
      -star (normalizedTrace (star (E * P) * C)) := by
    rw [← normalizedTrace_star, star_mul, star_star, hE, neg_mul, normalizedTrace_mul_comm]
    simp [normalizedTrace, mul_assoc, neg_div]
  rw [mul_sub, normalizedTrace_sub, a, b, Complex.sub_re, Complex.neg_re,
    Complex.star_def, Complex.conj_re]
  ring

theorem test_upper [NeZero d] (hU : IsSelfAdjoint U) (hE : star E = -E) (P : CMatrix d) :
    test U E (P * star P) ≤ 2 * hsNorm (U * P - P * U) ^ 2 := by
  let C := U * P - P * U
  have a : U * (P * star P) - P * star P * U = C * star P - P * star C := by
    simp only [C, star_sub, star_mul, hU.star_eq]
    noncomm_ring
  have b : normalizedTrace (star E * E * (P * star P)) =
      normalizedTrace (star (E * P) * (E * P)) := by
    rw [← mul_assoc, normalizedTrace_mul_comm, star_mul]
    simp only [mul_assoc]
  rw [test, a, skew_pair hE, b, normalizedTrace_gram, Complex.ofReal_re]
  have p := (le_abs_self _).trans (abs_normalizedTrace_pairing_re_le (E*P) C)
  change _ ≤ 2 * hsNorm C ^ 2
  linarith only [p, sq_nonneg (hsNorm (E*P) - 2*hsNorm C)]

end MIPStar.Connes.SmoothCover

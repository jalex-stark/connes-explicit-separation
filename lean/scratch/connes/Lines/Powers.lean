import scratch.connes.Lines.Interface
import scratch.connes.AltPort.FiniteUCPHeatBounds
import scratch.connes.AltPort.MatrixMarkovBimodule

/-! FINITE2.md §6. Two-sided estimates for the quadratic form of a long
power of the lazy channel. The lower bound retains the actual displacement.
The proof uses the geometric bound of GYZ, AltPort.FiniteUCPHeatBounds. -/
namespace MIPStar.Connes.Lines

open AltPort Crown
noncomputable section

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem geom_upper (T : H →L[ℂ] H) (h0 : 0 ≤ T) (h1 : T ≤ 1) (n : ℕ) :
    1 - T ^ n ≤ n • (1 - T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := finitePositivePower_complement_antitone T h0 h1 (Nat.zero_le n)
    rw [pow_zero,one_mul] at h
    rw [succ_nsmul]
    apply le_trans _ (add_le_add ih h)
    rw [mul_sub,mul_one,pow_succ]
    exact le_of_eq (by abel)

/-- Both inequalities hold at each vector, with no dimension factor. -/
theorem pair_bounds (T : H →L[ℂ] H) (h0 : 0 ≤ T) (h1 : T ≤ 1) (n : ℕ) (x : H) :
    (n : ℝ) * (inner ℂ ((T^n) x) ((1-T) ((T^n) x))).re ≤
      (inner ℂ x ((1-T^n) x)).re ∧
    (inner ℂ x ((1-T^n) x)).re ≤ (n : ℝ) * (inner ℂ x ((1-T) x)).re := by
  have hle : n • (T^(2*n) * (1 - T)) ≤ 1 - T^n :=
    (nsmul_le_nsmul_right (finitePositivePower_complement_antitone T h0 h1
      (by omega : n ≤ 2*n)) n).trans (finitePositivePower_geometric_bound T h0 h1 n)
  rw [finitePositivePower_energy_pairing T h0]
  have hl := operator_re_inner_mono hle x
  have hu := operator_re_inner_mono (geom_upper T h0 h1 n) x
  rw [← Nat.cast_smul_eq_nsmul ℂ,ContinuousLinearMap.smul_apply,inner_smul_right] at hl hu
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using
    And.intro hl hu

end Hilbert

variable {m h : ℕ} [NeZero m] [NeZero h] (W : Fin h → UnitaryMatrix m)

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

/-- For the upper estimate it costs n to pass to the long channel. The
lower estimate saves n when the argument is already smoothed. -/
theorem form_bounds (n : ℕ) (X : CMatrix m) :
    (n : ℝ) * matrixCoordinateEnergy W (heat W n X) ≤ (metric m).dot X (X - heat W n X) ∧
      (metric m).dot X (X - heat W n X) ≤ (n : ℝ) * matrixCoordinateEnergy W X := by
  let : CompleteSpace (FiniteMatrixHilbert m) := FiniteDimensional.complete ℂ _
  let V := fun j => matrixConjugationHilbertEquiv (W j)
  have hb := pair_bounds (lazyHilbertAverage V) (lazyHilbertAverage_nonneg V)
    (lazyHilbertAverage_le_one V) n (finiteMatrixHilbertEquiv m X)
  have he (Y : CMatrix m) :
      (inner ℂ (finiteMatrixHilbertEquiv m Y)
        ((1 - lazyHilbertAverage V) (finiteMatrixHilbertEquiv m Y))).re =
          matrixCoordinateEnergy W Y := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
      ← matrixLazyMarkov_hilbert,← map_sub,finiteMatrixHilbert_inner]
    exact matrixLazyMarkov_energy W Y
  rw [← matrixLazyMarkov_pow_hilbert,he,he,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,← matrixLazyMarkov_pow_hilbert,← map_sub,
    finiteMatrixHilbert_inner] at hb
  rw [metric_complex]
  exact hb

theorem form_pos (n : ℕ) (X : CMatrix m) : 0 ≤ (metric m).dot X (X - heat W n X) :=
  (mul_nonneg (Nat.cast_nonneg _) (matrixCoordinateEnergy_nonneg _ _)).trans
    (form_bounds W n X).1

#print axioms form_bounds

end
end MIPStar.Connes.Lines

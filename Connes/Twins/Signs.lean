module

public import Connes.GyzInterface

@[expose] public section
/-! FINITE2 §5. Two independent sign averages and the scaled unit-ball
hypothesis. The single sign calculation extends the arguments of GYZ
714041680d5a7125d0f475d63241e433fce65713, ThomGame/Analysis/
MatrixOrthogonalFamilyBounds.lean to any bounded signed family. -/

namespace MIPStar.Connes.Twins

open ThomGame.Analysis Matrix Finset
open scoped BigOperators Matrix.Norms.L2Operator

variable {d n h : ℕ} {U : Fin h → UnitaryMatrix d} {T : CMatrix d →ₗ[ℂ] CMatrix d}
  {κ β a : ℝ}

theorem root_scale (U : Fin h → UnitaryMatrix d) {a : ℝ} (ha : 0 < a) (X : CMatrix d) :
    Real.sqrt (matrixCoordinateEnergy U ((a : ℂ) • X)) =
      a * Real.sqrt (matrixCoordinateEnergy U X) := by
  have hp : matrixCoordinateEnergy U ((a : ℂ) • X) = a^2 * matrixCoordinateEnergy U X := by
    simp only [matrixCoordinateEnergy, mul_smul_comm, smul_mul_assoc, ← smul_sub, hsNorm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_pow, ← mul_sum]
    ring
  rw [hp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]

theorem ball_estimate (hc : FiniteUCPDefectControl U T κ β)
    (ha : 0 < a) (X : CMatrix d) (hx : matrixOpNorm X ≤ a) :
    hsNorm (X - T X) ≤ (Real.sqrt κ)⁻¹ * Real.sqrt (matrixCoordinateEnergy U X) + a * β ∧
    Real.sqrt (matrixCoordinateEnergy U (T X)) ≤ a * β := by
  have hp := inv_pos.mpr ha
  have hx' : matrixOpNorm (((a⁻¹ : ℝ) : ℂ) • X) ≤ 1 := by
    rw [matrixOpNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (inv_mul_cancel₀ ha.ne')
  have hdist := hc.distance _ hx'
  have henergy := hc.energy _ hx'
  rw [map_smul, ← smul_sub, hsNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    root_scale U hp] at hdist
  rw [map_smul, root_scale U hp] at henergy
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    rwa [mul_add, mul_left_comm a⁻¹ (Real.sqrt κ)⁻¹, inv_mul_cancel_left₀ ha.ne']
  · apply (mul_le_mul_iff_right₀ hp).mp
    rwa [inv_mul_cancel_left₀ ha.ne']

variable [NeZero d]

theorem one_sign (hc : FiniteUCPDefectControl U T κ β)
    (ha : 0 < a) (X : Fin n → CMatrix d)
    (hx : ∀ ε, matrixOpNorm (finiteSignSum X ε) ≤ a) :
    Real.sqrt (∑ i, hsNorm (X i - T (X i)) ^ 2) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∑ i, matrixCoordinateEnergy U (X i)) + a * β ∧
    (∑ i, matrixCoordinateEnergy U (T (X i))) ≤ (a * β)^2 := by
  have hstep (ε : Fin n → Bool) := ball_estimate hc ha _ (hx ε)
  constructor
  · have he := sqrt_expect_sq_le_of_pointwise
      (fun ε => hsNorm (finiteSignSum X ε - T (finiteSignSum X ε)))
      (fun ε => Real.sqrt (matrixCoordinateEnergy U (finiteSignSum X ε))) (Real.sqrt κ)⁻¹
      (a * β) (fun _ => hsNorm_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) (mul_nonneg ha.le hc.beta_nonneg)
      (fun ε => (hstep ε).1)
    simpa only [matrixSignSum_expect_defect_sq, Real.sq_sqrt (matrixCoordinateEnergy_nonneg U _),
      matrixSignSum_expect_energy] using he
  · rw [← matrixSignSum_expect_map_energy U T X]
    apply expect_le univ_nonempty
    exact fun ε _ => (Real.sqrt_le_iff.mp (hstep ε).2).2

/-- Each sign list contributes one second-moment identity. The additive
error aβ is independent of both sizes of the rectangle family. -/
theorem two_signs (hc : FiniteUCPDefectControl U T κ β)
    (ha : 0 < a) (X : Fin n → Fin n → CMatrix d)
    (hx : ∀ δ ε, matrixOpNorm (finiteSignSum (fun i => finiteSignSum (X i) δ) ε) ≤ a) :
    Real.sqrt (∑ i, ∑ j, hsNorm (X i j - T (X i j)) ^ 2) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∑ i, ∑ j, matrixCoordinateEnergy U (X i j)) + a * β ∧
    Real.sqrt (∑ i, ∑ j, matrixCoordinateEnergy U (T (X i j))) ≤ a * β := by
  let R := fun (δ : Fin n → Bool) i => finiteSignSum (X i) δ
  have hstep (δ : Fin n → Bool) := one_sign hc ha (R δ) (hx δ)
  have hb := mul_nonneg ha.le hc.beta_nonneg
  constructor
  · have hn (δ : Fin n → Bool) : 0 ≤ ∑ i, hsNorm (R δ i - T (R δ i)) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hu (δ : Fin n → Bool) : 0 ≤ ∑ i, matrixCoordinateEnergy U (R δ i) :=
      sum_nonneg fun _ _ => matrixCoordinateEnergy_nonneg U _
    have he := sqrt_expect_sq_le_of_pointwise
      (fun δ => Real.sqrt (∑ i, hsNorm (R δ i - T (R δ i)) ^ 2))
      (fun δ => Real.sqrt (∑ i, matrixCoordinateEnergy U (R δ i))) (Real.sqrt κ)⁻¹ (a * β)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _)) hb (fun δ => (hstep δ).1)
    simp only [Real.sq_sqrt (hn _), Real.sq_sqrt (hu _), expect_sum_comm] at he
    simpa only [R, matrixSignSum_expect_defect_sq, matrixSignSum_expect_energy] using he
  · have he : (𝔼 δ, ∑ i, matrixCoordinateEnergy U (T (R δ i))) ≤ (a * β)^2 :=
      expect_le univ_nonempty (fun δ _ => (hstep δ).2)
    apply Real.sqrt_le_iff.mpr
    refine ⟨hb, ?_⟩
    simpa only [R, expect_sum_comm, matrixSignSum_expect_map_energy] using he

#print axioms ball_estimate
#print axioms two_signs

end MIPStar.Connes.Twins

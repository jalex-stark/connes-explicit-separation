import Deprecated.Connes.Phase3Obstruction.Middle

/-!
Sharpen the window argument of Weighted/Window and Weighted/MatrixWindow.
The only relevant pairs that start outside [1/3−.01, 2/3+.01] have a
difference of at least .01. Thus the coefficient of the coordinate term
can be chosen large while paying little for the comparison projection.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Finset MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem gateNarrow {c x y b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : b ≤ 1) :
    gate c x y ≤ 10000 * (c * (y-x)^2) + 10 * (c * mismatch x b) := by
  have hm : 0 ≤ mismatch x b :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu)) (mul_nonneg (sq_nonneg _) hb)
  unfold gate
  split
  · positivity
  · rename_i h
    have p : 1 ≤ 10000*(y-x)^2 + 10*mismatch x b := by
      by_cases l : y-x ≤ -(1/100)
      · nlinarith only [hm,l]
      by_cases u : 1/100 ≤ y-x
      · nlinarith only [hm,u]
      have a : 1/3-1/100 ≤ x := by
        by_contra! hh
        exact h (.inl ⟨by linarith,by linarith⟩)
      have e : x ≤ 2/3+1/100 := by
        by_contra! hh
        exact h (.inr ⟨by linarith,by linarith⟩)
      have ax : 1 ≤ 10*x^2 := by nlinarith only [a]
      have ex : 1 ≤ 10*(1-x)^2 := by nlinarith only [e]
      unfold mismatch
      linarith only [mul_le_mul_of_nonneg_right ax (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_right ex hb, sq_nonneg (y-x)]
    linarith only [mul_le_mul_of_nonneg_left p hc]

variable {d h : ℕ} [NeZero h] {X P : CMatrix d} {r s : ℝ}

theorem coareaNarrow (hx : Matrix.IsHermitian X) (hp : IsStarProjection P)
    (U : Fin h → UnitaryMatrix d) :
    (∫ t in (1/3:ℝ)..(2/3:ℝ), matrixCoordinateEnergy U (matrixSpectralCut X t)) ≤
      Real.sqrt ((10000 * matrixCoordinateEnergy U X + 10 * (hsNorm (X-P)^2/4)) *
        matrixCoordinateEnergy U X) := by
  have hm : (∑ p : Fin d × Fin d, gate (matrixEnergyWeight (matrixEigenbasisTuple hx U)
      p.1 p.2) (hx.eigenvalues p.1) (hx.eigenvalues p.2)) ≤
      10000 * matrixCoordinateEnergy U X + 10 * (hsNorm (X-P)^2/4) := by
    obtain ⟨b,hb,hq⟩ := mismatch_eq hx hp
    rw [Fintype.sum_prod_type,matrixCoordinateEnergy_spectral hx, ← hq,
      ← mismatch_sum (matrixEigenbasisTuple hx U) (fun i => mismatch (hx.eigenvalues i) (b i))]
    simp only [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      gateNarrow (matrixEnergyWeight_nonneg _ _ _) (hb i).1 (hb i).2
  have v := window_coarea
    (fun p : Fin d × Fin d => matrixEnergyWeight (matrixEigenbasisTuple hx U) p.1 p.2)
    (fun p => hx.eigenvalues p.1) (fun p => hx.eigenvalues p.2)
    (fun p => matrixEnergyWeight_nonneg _ p.1 p.2) hm
  simp only [Fintype.sum_prod_type, ← matrixSpectralCut_energy hx,
    ← matrixCoordinateEnergy_spectral hx] at v
  exact v

theorem inNarrow {a b : ℝ} (ha : 0 ≤ a) (har : a ≤ r^2)
    (hb : 0 ≤ b) (hbs : b ≤ s) (hr : 0 ≤ r) (hs : 1000*r ≤ s) :
    Real.sqrt ((10000 * a + 10 * (b^2/4)) * a) ≤ 5/3*r*s := by
  have h := hb.trans hbs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have m : (10000 * a + 10 * (b^2/4)) ≤ (5/3)^2*s^2 := by
    linarith only [har, pow_le_pow_left₀ (by positivity) hs 2,
      pow_le_pow_left₀ hb hbs 2, sq_nonneg s]
  exact (mul_le_mul m har ha (by positivity)).trans_eq (by ring)

theorem cutNarrow (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : 1000*r ≤ s) (hm : hsNorm (P-X) ≤ s) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ Q ≤ (3:ℝ) • X ∧
      hsNorm (P-Q) ≤ 3*s ∧ cost U Q ≤ 5*r*s := by
  rw [hsNorm_sub_comm] at hm
  rw [cost_egy,Real.sqrt_le_iff] at hr
  have ha := hx.isSelfAdjoint.isHermitian
  have hc := (coareaNarrow ha hp U).trans
    (inNarrow (matrixCoordinateEnergy_nonneg _ _) hr.2 (hsNorm_nonneg _) hm hr.1 hs)
  obtain ⟨t,ht,he⟩ := exists_le_intervalIntegral_average (by norm_num : (1/3:ℝ) < 2/3)
    (matrixSpectralCut_energy_intervalIntegrable ha U _ _)
  refine ⟨_,matrixSpectralCut_isStarProjection ha t,?_,?_,?_⟩
  · have pt : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have l : t⁻¹ ≤ 3 := by
      rw [inv_eq_one_div, div_le_iff₀ pt]
      linarith only [ht.1]
    exact (matrixSpectralCut_le_scaled hx pt).trans (smul_le_smul_of_nonneg_right l hx)
  · rw [hsNorm_sub_comm]
    have p := (hsNorm_nonneg _).trans hm
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    exact (matrixSpectralCut_distance_le ha hp t ht).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsNorm_nonneg _) hm 2)
        (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring))
  · rw [cost_egy]
    apply he.trans
    exact (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2/3-1/3)).trans
      (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2/3-1/3)]
          linarith only)

#print axioms cutNarrow
end MIPStar.Connes.Phase3Obstruction

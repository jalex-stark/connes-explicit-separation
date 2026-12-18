module

public import Connes.Weighted.MatrixWindow
public import Connes.CrownWeak

@[expose] public section
/-! A cut in the middle third with movement and energy controlled
by the comparison projection. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h : ℕ} [NeZero h] {X P : CMatrix d} {r s : ℝ}

theorem window_scalar {a b : ℝ} (ha : 0 ≤ a) (har : a ≤ r^2)
    (hb : 0 ≤ b) (hbs : b ≤ s) (hr : 0 ≤ r) (hs : r ≤ s) :
    Real.sqrt (36 * (a + b^2/4) * a) ≤ 8*r*s := by
  have h := hr.trans hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have m : 36 * (a + b^2/4) ≤ 64*s^2 := by
    linarith only [har, pow_le_pow_left₀ hr hs 2, pow_le_pow_left₀ hb hbs 2, sq_nonneg s]
  exact (mul_le_mul m har ha (by positivity)).trans_eq (by ring)

theorem middle (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : r ≤ s) (hm : hsNorm (P-X) ≤ s) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ Q ≤ (4:ℝ) • X ∧
      hsNorm (P-Q) ≤ 3*s ∧ cost U Q ≤ 32*r*s := by
  rw [hsNorm_sub_comm] at hm
  rw [cost_egy,Real.sqrt_le_iff] at hr
  have ha := hx.isSelfAdjoint.isHermitian
  have hc := (matrix_window_coarea ha hp U).trans
    (window_scalar (matrixCoordinateEnergy_nonneg _ _) hr.2 (hsNorm_nonneg _) hm hr.1 hs)
  obtain ⟨t,ht,he⟩ := exists_le_intervalIntegral_average (by norm_num : (1/3:ℝ) < 2/3)
    (matrixSpectralCut_energy_intervalIntegrable ha U _ _)
  refine ⟨_,matrixSpectralCut_isStarProjection ha t,?_,?_,?_⟩
  · have pt : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have l : t⁻¹ ≤ 4 := by
      rw [inv_eq_one_div, div_le_iff₀ pt]
      linarith only [ht.1]
    exact (matrixSpectralCut_le_scaled hx pt).trans (smul_le_smul_of_nonneg_right l hx)
  · rw [hsNorm_sub_comm]
    have p := hr.1.trans hs
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    exact (matrixSpectralCut_distance_le ha hp t ht).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsNorm_nonneg _) hm 2)
        (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring))
  · rw [cost_egy]
    apply he.trans
    exact (div_le_div_of_nonneg_right hc (by norm_num : (0:ℝ) ≤ 2/3-1/3)).trans
      (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2/3-1/3)]
          linarith only [mul_nonneg hr.1 (hr.1.trans hs)])

#print axioms middle
end MIPStar.Connes.Weighted

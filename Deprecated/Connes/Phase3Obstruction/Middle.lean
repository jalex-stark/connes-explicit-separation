import Deprecated.Connes.Phase3Obstruction.Start

/-!
The cut and ledger proofs adapt Weighted/Middle.lean, HingeAccount.lean
and Accel/Ledger.lean. They keep the actual order factor 3 at the
left endpoint and use a small-energy condition at every middle cut.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {d h : ℕ} [NeZero h] {X P : CMatrix d} {r s : ℝ}

theorem inThird {a b : ℝ} (ha : 0 ≤ a) (har : a ≤ r^2)
    (hb : 0 ≤ b) (hbs : b ≤ s) (hr : 0 ≤ r) (hs : 16*r ≤ s) :
    Real.sqrt (36 * (a + b^2/4) * a) ≤ 10/3*r*s := by
  have h := hb.trans hbs
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have m : 36 * (a + b^2/4) ≤ (10/3)^2*s^2 := by
    linarith only [har, pow_le_pow_left₀ (by positivity) hs 2,
      pow_le_pow_left₀ hb hbs 2, sq_nonneg s]
  exact (mul_le_mul m har ha (by positivity)).trans_eq (by ring)

theorem cutThird (U : Fin h → UnitaryMatrix d) (hp : IsStarProjection P) (hx : 0 ≤ X)
    (hr : Real.sqrt (cost U X) ≤ r) (hs : 16*r ≤ s) (hm : hsNorm (P-X) ≤ s) :
    ∃ Q : CMatrix d, IsStarProjection Q ∧ Q ≤ (3:ℝ) • X ∧
      hsNorm (P-Q) ≤ 3*s ∧ cost U Q ≤ 10*r*s := by
  rw [hsNorm_sub_comm] at hm
  rw [cost_egy,Real.sqrt_le_iff] at hr
  have ha := hx.isSelfAdjoint.isHermitian
  have hc := (matrix_window_coarea ha hp U).trans
    (inThird (matrixCoordinateEnergy_nonneg _ _) hr.2 (hsNorm_nonneg _) hm hr.1 hs)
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

variable [NeZero d] {B : Base d} {n k : ℕ}

private theorem scoreThree (B : Base d) (h : P ≤ (3:ℝ) • X) :
    scoreAt B P ≤ 3*scoreAt B X :=
  (score_mono B h).trans_eq (map_smul (score B) (3:ℝ) X)

theorem recutThird (h : Account B n k r X) (hy : P ≤ (3:ℝ) • X)
    (hs : 3*r^2 ≤ s^2) : Account B n k s P := by
  constructor
  · intro i hi j
    apply le_trans _ ((mul_le_mul_of_nonneg_left (h.paid i hi j)
      (by norm_num : (0:ℝ) ≤ 3)).trans hs)
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    have m := ((sound_track B (j,t)).mult ((sound_block B n).pow i)).mono hy
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at m
    exact scoreThree B m
  · intro i hi j
    apply le_trans _ ((mul_le_mul_of_nonneg_left (h.extra i hi j)
      (by norm_num : (0:ℝ) ≤ 3)).trans hs)
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    have m := (sound_probe B n i j t).mono hy
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at m
    exact scoreThree B m

#print axioms recutThird
#print axioms cutThird
end MIPStar.Connes.Phase3Obstruction

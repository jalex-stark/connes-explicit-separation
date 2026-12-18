module

public import Connes.FineCut.Coarea
public import Connes.GyzInterface

/-!
# Active mass bounded by the variance of the smoothed family

The Gao–Yu–Zhi matrix weights charge only pairs with one endpoint
in [a,1] and one in [0,b]. For 1/2 ≤ a ≤ b ≤ 1−m each such pair
satisfies x(1−y)+y(1−x) ≥ m. The sum of these expressions is exactly
the energy plus half the positive variance.
-/

@[expose] public section
namespace MIPStar.Connes.Pulse

open ThomGame.Analysis FineCut
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {X : CMatrix d} {m a b x y : ℝ}

noncomputable def variance (X : CMatrix d) := (normalizedTrace (X-X*X)).re

theorem interval (hx : 1/2 ≤ x) (hu : x ≤ 1) (hy : y ≤ 1-m) (hm : m ≤ 1/2) :
    m ≤ (y-x)^2 + ((x-x*x)+(y-y*y)) := by
  by_cases h : y ≤ 1/2
  · linarith only [hm,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  linarith only [hy,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (not_le.mp h).le)]

theorem active_bound (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1-m)
    (hl : 0 ≤ x) (hu : x ≤ 1) (hl' : 0 ≤ y) (hu' : y ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) :
    m * active a b c x y ≤ c * (y-x)^2 + c * ((x-x*x)+(y-y*y)) := by
  have hm : m ≤ 1/2 := by linarith only [ha,hab,hb]
  rw [active]
  split_ifs with hh
  · have h : m ≤ (y-x)^2 + ((x-x*x)+(y-y*y)) := by
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact interval (ha.trans h₁) hu (h₂.trans hb) hm
      linarith only [interval (ha.trans h₁) hu' (h₂.trans hb) hm]
    rw [mul_comm m,←mul_add]
    exact mul_le_mul_of_nonneg_left h hc
  rw [mul_zero]
  exact add_nonneg (mul_nonneg hc (sq_nonneg _)) (mul_nonneg hc
    (add_nonneg (sub_nonneg.mpr (mul_le_of_le_one_right hl hu))
      (sub_nonneg.mpr (mul_le_of_le_one_right hl' hu'))))

theorem variance_eq (hX : Matrix.IsHermitian X) :
    variance X = (∑ i, (hX.eigenvalues i - hX.eigenvalues i * hX.eigenvalues i)) / d := by
  have hid : cfc (fun x : ℝ => x) X = X := cfc_id' ℝ X hX
  have hh := matrix_cfc_trace hX (fun x : ℝ => x-x*x)
  rw [cfc_sub _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    cfc_mul _ _ X (X.finite_real_spectrum.continuousOn _) (X.finite_real_spectrum.continuousOn _),
    hid] at hh
  exact hh

theorem mass_le [NeZero h] (U : Fin h → UnitaryMatrix d)
    (hX : Matrix.IsHermitian X) (hp : 0 ≤ X) (hu : X ≤ 1)
    (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 1-m) :
    m * mass hX U a b ≤ matrixCoordinateEnergy U X + variance X / 2 := by
  let W := matrixEigenbasisTuple hX U
  let e := hX.eigenvalues
  have hp' (i : Fin d) : 0 ≤ e i :=
    spectrum_nonneg_of_nonneg hp (hX.eigenvalues_mem_spectrum_real i)
  have hu' (i : Fin d) : e i ≤ 1 :=
    (CFC.le_one_iff (R := ℝ) X hp.isSelfAdjoint).mp hu _ (hX.eigenvalues_mem_spectrum_real i)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      active_bound ha hab hb (hp' i) (hu' i) (hp' j) (hu' j) _ (matrixEnergyWeight_nonneg W i j)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hh
  rw [matrixCoordinateEnergy_spectral hX,variance_eq hX,← weight_sum W (fun i => e i - e i*e i),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hh

end MIPStar.Connes.Pulse

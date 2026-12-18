module

public import Connes.GyzInterface

/-!
# Spectral pairs capable of crossing an interval

We adapt the restricted coarea argument from Gao–Yu–Zhi's
SpectralRestrictedCoarea in ThomGame.Analysis. For an interval at distance m
from both endpoints, any crossing must either separate two noticeably
different eigenvalues or use an eigenvalue far from both 0 and 1.
This retains the square of the distance to the comparison projection.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open ThomGame.Analysis MeasureTheory Set
open scoped BigOperators

variable {m a b x y : ℝ}

noncomputable def defect (x : ℝ) : ℝ := min (x^2) ((1-x)^2)
noncomputable def active (a b c x y : ℝ) : ℝ :=
  if (a ≤ x ∧ y ≤ b) ∨ (a ≤ y ∧ x ≤ b) then c else 0

theorem defect_nonneg (x : ℝ) : 0 ≤ defect x := le_min (sq_nonneg _) (sq_nonneg _)

theorem defect_le (x p : ℝ) (hl : 0 ≤ p) (hu : p ≤ 1) :
    defect x ≤ x^2 * (1-p) + (1-x)^2 * p := by
  have ha := mul_le_mul_of_nonneg_right (show defect x ≤ x^2 from min_le_left _ _)
    (sub_nonneg.mpr hu)
  have hb := mul_le_mul_of_nonneg_right (show defect x ≤ (1-x)^2 from min_le_right _ _) hl
  linarith only [ha,hb]

theorem gap (hm : 0 ≤ m) (hx : m ≤ x) (hy : y ≤ 1-m) :
    m^2 ≤ 2 * ((y-x)^2 + defect x) := by
  have h1 := pow_le_pow_left₀ hm hx 2
  have h2 := pow_le_pow_left₀ hm (show m ≤ 1-y by linarith only [hy]) 2
  unfold defect
  rcases min_choice (x^2) ((1-x)^2) with he|he
  · rw [he]
    linarith only [h1,sq_nonneg (y-x),sq_nonneg x]
  rw [he]
  linarith only [h2,sq_nonneg ((1-x) - (x-y))]

theorem active_bound (hm : 0 ≤ m) (ha : m ≤ a) (hb : b ≤ 1-m)
    (x y c : ℝ) (hc : 0 ≤ c) :
    m^2 * active a b c x y ≤
      2 * (c * (y-x)^2 + c * (defect x + defect y)) := by
  rw [active]
  split_ifs with hh
  · have hi : m^2 ≤ 2 * ((y-x)^2 + (defect x + defect y)) := by
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · linarith only [gap hm (ha.trans h₁) (h₂.trans hb),defect_nonneg y]
      linarith only [gap hm (ha.trans h₁) (h₂.trans hb),defect_nonneg x]
    linarith only [mul_le_mul_of_nonneg_right hi hc]
  rw [mul_zero]
  exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hc (sq_nonneg _))
    (mul_nonneg hc (add_nonneg (defect_nonneg x) (defect_nonneg y))))

theorem active_eq {t : ℝ} (ht : t ∈ Icc a b) (x y c : ℝ) :
    c * (spectralStep t y - spectralStep t x)^2 =
      active a b c x y * (spectralStep t y - spectralStep t x)^2 := by
  rw [active]
  split_ifs with hh
  · rfl
  by_cases hx : t ≤ x
  · have hy : t ≤ y := by
      by_contra! h
      exact hh (.inl ⟨ht.1.trans hx,h.le.trans ht.2⟩)
    simp [spectralStep,hx,hy]
  have hy : ¬ t ≤ y := fun h => hh (.inr ⟨ht.1.trans h,(le_of_not_ge hx).trans ht.2⟩)
  simp [spectralStep,hx,hy]

theorem weighted_coarea {ι : Type*} [Fintype ι] (hab : a ≤ b) (c x y : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    (∫ s in a..b, ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i))^2) ≤
      Real.sqrt ((∑ i, active a b (c i) (x i) (y i)) * ∑ i, c i * (y i - x i)^2) := by
  let w := fun i => active a b (c i) (x i) (y i)
  have hw (i : ι) : 0 ≤ w i := by
    simp only [w,active]
    split_ifs <;> first | exact hc i | exact le_rfl
  have he : (∫ s in a..b, ∑ i, c i * (spectralStep s (y i) - spectralStep s (x i))^2) =
      ∫ s in a..b, ∑ i, w i * (spectralStep s (y i) - spectralStep s (x i))^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact Finset.sum_congr rfl fun _ _ => active_eq ht _ _ _
  rw [he]
  refine (weighted_spectralStep_coarea a b hab w x y hw).trans (Real.sqrt_le_sqrt ?_)
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => hw i)
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [w,active]
  split_ifs <;> first | exact hc i | exact le_rfl

end MIPStar.Connes.FineCut

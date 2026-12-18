module

public import Connes.MatrixSupport.Variation
public import Connes.GyzInterface

/-!
# Positive Cheeger bound with a vertex potential

The layer integral also transports a nonnegative scalar cost on each
vertex. The final Cauchy step uses the linear bound on that cost once.
The coarea integral adapts Gao–Yu–Zhi, ThomGame Analysis,
FiniteCheegerPositive, revision 714041680d5a7125d0f475d63241e433fce65713.
-/

@[expose] public section
namespace MIPStar.Connes.Vary
open MIPStar.Connes.MatrixSupport

open AltPort MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

theorem variation (w : ι → ι → ℝ) (a k : ι → ℝ) (α ρ : ℝ)
    (hl : ∀ s : ℝ, 0 < s → α * ρ * (∑ i, spectralStep s (a i ^ 2)) ≤
      finiteWeightedEnergy w (fun i => spectralStep s (a i ^ 2)) +
        ∑ i, k i * spectralStep s (a i^2)) :
    α * (ρ * ∑ i, a i^2) ≤ finiteSquareVariation w a + ∑ i, k i * a i^2 := by
  have hI : Integrable (fun s => α * ρ * (∑ i, positiveSpectralStep s (a i ^ 2))) :=
    (integrable_finset_sum Finset.univ
      (fun i _ => positiveSpectralStep_integrable (a i ^ 2))).const_mul (α * ρ)
  have hK : ∀ i ∈ Finset.univ, Integrable (fun s => k i * positiveSpectralStep s (a i ^ 2)) :=
    fun i _ => (positiveSpectralStep_integrable (a i ^ 2)).const_mul (k i)
  have hp (s : ℝ) : α * ρ * (∑ i, positiveSpectralStep s (a i ^ 2)) ≤
      finiteWeightedEnergy w (fun i => positiveSpectralStep s (a i ^ 2)) +
        ∑ i, k i * positiveSpectralStep s (a i^2) := by
    by_cases hs : 0 < s
    · simpa only [positiveSpectralStep_of_pos hs] using hl s hs
    simp only [positiveSpectralStep_of_nonpos (le_of_not_gt hs) (sq_nonneg _),
      finiteWeightedEnergy, Finset.sum_const_zero, mul_zero, sub_self,
      zero_pow (by decide : 2 ≠ 0),zero_add,le_refl]
  have he := finiteWeightedEnergy_positive_levels_integrable w a
  have hk := integrable_finset_sum Finset.univ hK
  have hh := integral_mono hI (he.add hk) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add he hk,finiteWeightedEnergy_positive_levels_integral,integral_const_mul,
    integral_finset_sum Finset.univ (fun i _ => positiveSpectralStep_integrable (a i ^ 2)),
    integral_finset_sum Finset.univ hK] at hh
  simpa only [integral_const_mul,positiveSpectralStep_integral (sq_nonneg _),mul_assoc] using hh

theorem scalar {α M K S E : ℝ} (ha : 0 ≤ α) (hm : 0 ≤ M) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hl : α*M ≤ S+K) (hu : S^2 ≤ E*M) : α^2*M ≤ E+2*α*K := by
  rcases hm.eq_or_lt with h|h
  · rw [←h,mul_zero]
    positivity
  apply (mul_le_mul_iff_left₀ h).mp
  linarith only [hu,mul_le_mul_of_nonneg_left hl (mul_nonneg ha hm),sq_nonneg (α*M-S)]

theorem weighted (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    {α ρ : ℝ} (ha : 0 ≤ α) (hr : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j, w i j = ρ / 4) (hcol : ∀ j, ∑ i, w i j = ρ / 4)
    (a k : ι → ℝ) (hk : ∀ i, 0 ≤ k i)
    (hl : ∀ s : ℝ, 0 < s → α * ρ * (∑ i, spectralStep s (a i ^ 2)) ≤
      finiteWeightedEnergy w (fun i => spectralStep s (a i ^ 2)) +
        ∑ i, k i * spectralStep s (a i^2)) :
    α^2 * (ρ * ∑ i, a i^2) ≤ finiteWeightedEnergy w a + 2*α * ∑ i, k i * a i^2 :=
  scalar ha (mul_nonneg hr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hk i) (sq_nonneg _))
    (finiteWeightedEnergy_nonneg w hw a) (variation w a k α ρ hl)
    (finiteSquareVariation_sq_le w hw hrow hcol a)

end MIPStar.Connes.Vary

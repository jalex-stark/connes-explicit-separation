module

public import Connes.MatrixSupport.Variation
public import Connes.Remedy.Interface
public import Connes.GyzInterface

/-! Median reduction for a positive half-support inequality.
Adapted from Gao–Yu–Zhi, ThomGame Analysis, FiniteCheeger
revision 714041680d5a7125d0f475d63241e433fce65713. -/

@[expose] public section
namespace MIPStar.Connes.Remedy
open MIPStar.Connes.MatrixSupport

open AltPort Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem median (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) {g ρ : ℝ} (hg : 0 ≤ g) (hρ : 0 ≤ ρ)
    (hl : ∀ p : ι → ℝ, (∀ i, 0 ≤ p i) →
      2 * (Finset.univ.filter (fun i => 0 < p i)).card ≤ Fintype.card ι →
      g * (ρ * ∑ i, p i^2) ≤ finiteWeightedEnergy w p)
    (a : ι → ℝ) :
    g * (ρ * ∑ i, (a i - (∑ j, a j) / Fintype.card ι) ^ 2) ≤ finiteWeightedEnergy w a := by
  obtain ⟨m, hmlo, hmhi⟩ := exists_finite_median a
  let p : ι → ℝ := fun i => max (a i - m) 0
  let n : ι → ℝ := fun i => max (-(a i - m)) 0
  have hps : 2 * (Finset.univ.filter (fun i => 0 < p i)).card ≤ Fintype.card ι := by
    simpa only [p, lt_max_iff, lt_self_iff_false, or_false, sub_pos] using hmhi
  have hns : 2 * (Finset.univ.filter (fun i => 0 < n i)).card ≤ Fintype.card ι := by
    simpa only [n, lt_max_iff, lt_self_iff_false, or_false, neg_pos, sub_neg] using hmlo
  have hp := hl p
    (fun _ => le_max_right _ _) hps
  have hn := hl n
    (fun _ => le_max_right _ _) hns
  have hmass : (∑ i, (a i - m) ^ 2) = (∑ i, p i ^ 2) + ∑ i, n i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (real_pos_neg_sq (a i - m)).symm
  have hcenter : g * (ρ * ∑ i, (a i - m) ^ 2) ≤ finiteWeightedEnergy w a := by
    calc
      _ = g * (ρ * ∑ i, p i ^ 2) + g * (ρ * ∑ i, n i ^ 2) := by rw [hmass]; ring
      _ ≤ finiteWeightedEnergy w p + finiteWeightedEnergy w n := add_le_add hp hn
      _ ≤ _ := finiteWeightedEnergy_pos_neg_le w hw a m
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (finite_sum_sq_sub_mean_le a m) hρ) hg).trans hcenter

end MIPStar.Connes.Remedy

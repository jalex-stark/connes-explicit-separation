module

public import scratch.connes.Refine.Prune

/-! Bound the discarded mass, then obtain the overlap cover. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ} {c : Channel U v}

set_option exponentiation.threshold 2048

private theorem test_arithmetic {m e u t : ℝ} (hv : 0 ≤ v) (hsmall : v ≤ (1/2:ℝ)^300)
    (hk : m / 32 ≤ u + 2^84 * t)
    (he : e ≤ (1/2:ℝ)^30 * m)
    (hu : u ≤ 2*1024^2*e + 1/128*m + (2+128*1025^2)*(rad⁻¹*v)^2)
    (ht : t ≤ (rad⁻¹*v)^2) : m ≤ budget := by
  have hx : (rad⁻¹*v)^2 ≤ (rad⁻¹ * (1/2:ℝ)^300)^2 :=
    pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr rad_pos.le) hv)
      (mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr rad_pos.le)) 2
  generalize (rad⁻¹*v)^2 = r at hu ht hx
  norm_num [budget, rad] at hx ⊢
  linarith only [hx,hk,he,hu,ht]

namespace Layer.Discard

variable {b : Layer c n} (a : b.Discard)

theorem cost (j : a.Index) : (normalizedTrace (a.tests j)).re / 32 ≤
    c.variance (a.tests j) + 2^84 * matrixCoordinateEnergy U (b.trial (a.tests j)) := by
  obtain ⟨hp,hn,hle,hr,_⟩ := a.fail _ _ j.2.prop
  exact b.test j.1 _ hp hn hle hr

theorem tests_energy :
    (∑ j : a.Index, matrixCoordinateEnergy U (a.tests j)) ≤
      (1/2:ℝ)^30 * ∑ j : a.Index, (normalizedTrace (a.tests j)).re := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (a.fail _ _ j.2.prop).2.2.2.2.le

variable [NeZero d]

theorem loss (hv : v ≤ (1/2:ℝ)^300) :
    (∑ i, (normalizedTrace (b.Q i - a.P i)).re) ≤ budget := by
  classical
  rw [a.loss_eq]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => a.cost j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hh
  have hp (j : a.Index) : IsStarProjection (a.tests j) := a.local_proj _ _
  exact test_arithmetic c.defect.beta_nonneg hv hh a.tests_energy
    (c.variance_scaled a.tests hp (inv_pos.mpr rad_pos) a.total_bound)
    (b.trial_energy a.tests (fun j => (hp j).nonneg) a.total_bound)

theorem sum_rank : (∑ i, (a.P i).rank) ≤ 3 * d := by
  have hf := matrixProjectionSumIndex_card_le_three b.proj
    (by simpa only [normalizedTrace_re,matrixTraceReal] using b.total)
  rw [matrixProjectionSumIndex_card] at hf
  exact (Finset.sum_le_sum fun i _ =>
    matrixSubprojection_rank_le (a.proj i) (b.proj i) (a.le i)).trans hf

variable [NeZero h]

theorem sum_energy (hv : v ≤ (1/2:ℝ)^300) :
    (∑ i, matrixCoordinateEnergy U (a.P i)) ≤ (1/2:ℝ)^373 := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    SmoothCover.deletion_energy U (a.proj i) (b.proj i) (a.le i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  exact ht.trans ((add_le_add (mul_le_mul_of_nonneg_left b.energy (by norm_num))
    (mul_le_mul_of_nonneg_left (a.loss hv) (by norm_num))).trans deletion_budget)

include a in
theorem cover (hv : v ≤ (1/2:ℝ)^300) : Nonempty (OverlapCover U n) :=
  ⟨a.P, a.proj, a.sum_rank, a.sum_energy hv, b.coverage a.P a.proj a.le (a.loss hv),
    (Finset.sum_le_sum fun i _ => a.le i).trans b.bounded, a.expansion⟩

end Layer.Discard

theorem cover_of_history [NeZero d] [NeZero h]
    (a : History U n) (c : Channel U tolerance) : Nonempty (OverlapCover U n) := by
  obtain ⟨r⟩ := choose_round a c
  obtain ⟨b⟩ := r.to_layer
  obtain ⟨s⟩ := b.pick
  exact s.cover (by norm_num [tolerance])

end MIPStar.Connes.Refine

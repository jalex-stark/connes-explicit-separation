module

public import scratch.connes.Refine.Mass
public import scratch.connes.Refine.Round
public import scratch.connes.Cover.Coverage

/-! Total positive trace loss after high cutting and discarding
an additional family of low total mass. -/

@[expose] public section
namespace MIPStar.Connes.Refine.Round

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} [NeZero d]
variable {a : History U n} {c : Channel U tolerance} (b : Round a c)

noncomputable def miss (i : Fin n) := hsNorm ((1 - b.Q i) * cap (a.D i) (2 * rad))

theorem miss_sum : (∑ i, b.miss i ^ 2) ≤ 2 * varBound / width := by
  apply (le_div_iff₀ width_pos).mpr
  rw [mul_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ =>
    c.cap_loss (a.positive i) (2 * rad) b.interval.2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (a.D_variance c) (by norm_num)

theorem total_miss :
    (∑ i, Real.sqrt (normalizedTrace (a.F i)).re * b.miss i) ≤
      Real.sqrt (8/3) * Real.sqrt (2 * varBound / width) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_
    (Real.sqrt_le_sqrt b.miss_sum) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply Real.sqrt_le_sqrt
  refine le_trans ?_ a.mass
  apply Finset.sum_le_sum
  intro i _
  have he : 0 ≤ (normalizedTrace (a.F i)).re := by
    rw [← SmoothCover.proj_trace (a.proj i)]
    exact sq_nonneg _
  rw [Real.sq_sqrt he]

theorem total_loss : (∑ i, (normalizedTrace (a.D i - b.Q i)⁺).re) ≤
    2 * rad * (8/3) + 2 * Real.sqrt (8/3) * Real.sqrt (2 * varBound / width) := by
  refine (Finset.sum_le_sum fun i _ => capped_trace (a.positive i) (a.D_le i) first_level.le
    (a.proj i) (a.D_rank i) (b.proj i)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left b.total_miss (by norm_num))
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left a.mass first_level.le

theorem coverage (P : Fin n → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hle : ∀ i, P i ≤ b.Q i)
    (hcost : (∑ i, (normalizedTrace (b.Q i - P i)).re) ≤ budget) :
    (normalizedTrace (1 - ∑ i, P i : CMatrix d)⁺).re ≤ 9 * rad := by
  have he := Cover.positive_trace_comparison a.D P (fun i => (a.positive i).isSelfAdjoint)
    hp a.D_sum
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    SmoothCover.rounded_trim_trace (a.positive i) (b.proj i) (hp i) (hle i)
  rw [Finset.sum_add_distrib] at ht
  exact he.trans ((add_le_add a.missing (ht.trans
    (add_le_add b.total_loss hcost))).trans coverage_budget)

end MIPStar.Connes.Refine.Round

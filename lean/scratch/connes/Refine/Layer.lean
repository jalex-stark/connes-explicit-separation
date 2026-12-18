module

public import scratch.connes.Refine.Test
public import scratch.connes.Refine.Scaled
public import scratch.connes.Refine.Coverage

/-! A family of projections before excluding half-rank obstructions.
The test images need not be projections. This form permits several
applications of the channel before a test is cut. -/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {a : History U n} {c : Channel U v} {p Y : CMatrix d}

/-- The minimum-rank step forces each bad half-rank test to pay in
variance or in the energy of its image. -/
theorem test_cost [NeZero d] [NeZero h] (i : Fin n)
    (hp : IsStarProjection p) (hne : p ≠ 0)
    (hhalf : 2 * (1 - 8 * width) * (normalizedTrace p).re ≤ (normalizedTrace (a.F i)).re)
    (hy : 0 ≤ Y) (hy1 : Y ≤ 1) (htrace : normalizedTrace Y = normalizedTrace p)
    (hover : (normalizedTrace p).re - 2*c.variance p ≤ (normalizedTrace (p * Y)).re)
    (hleak : (normalizedTrace ((1 - a.S i) * Y)).re ≤ 4 * width * (normalizedTrace p).re) :
    (normalizedTrace p).re / 32 ≤ c.variance p + 2^84 * matrixCoordinateEnergy U Y := by
  by_cases h : (normalizedTrace p).re / 32 ≤ c.variance p
  · exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (matrixCoordinateEnergy_nonneg _ _)))
  have he := test_obstruction i hp hne hhalf hy hy1 htrace
    (by linarith only [hover, not_le.mp h]) hleak
  linarith only [he,c.variance_nonneg hp,matrixProjection_trace_re_pos hp hne]

structure Layer (c : Channel U v) (n : ℕ) where
  Q : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (Q i)
  total : (∑ i, (normalizedTrace (Q i)).re) ≤ 3
  energy : (∑ i, matrixCoordinateEnergy U (Q i)) ≤ budget
  bounded : (∑ i, Q i) ≤ rad⁻¹ • (1 : CMatrix d)
  coverage : ∀ P : Fin n → CMatrix d, (∀ i, IsStarProjection (P i)) →
    (∀ i, P i ≤ Q i) → (∑ i, (normalizedTrace (Q i - P i)).re) ≤ budget →
    (normalizedTrace (1 - ∑ i, P i : CMatrix d)⁺).re ≤ 9 * rad
  trial : CMatrix d → CMatrix d
  trial_energy : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → CMatrix d),
    (∀ i, 0 ≤ P i) → (∑ i, P i) ≤ rad⁻¹ • (1 : CMatrix d) →
    (∑ i, matrixCoordinateEnergy U (trial (P i))) ≤ (rad⁻¹*v)^2
  test : ∀ i (p : CMatrix d), IsStarProjection p → p ≠ 0 → p ≤ Q i →
    2 * p.rank ≤ (Q i).rank →
    (normalizedTrace p).re / 32 ≤ c.variance p + 2^84 * matrixCoordinateEnergy U (trial p)

/-- Transfer the leakage to the original cut by trace self-adjointness. -/
theorem leakage_transfer (c : Channel U v) {Q S : CMatrix d} (hp : IsStarProjection p)
    (hQ : IsStarProjection Q) (hle : p ≤ Q) (hh : (1-2*width) • Q ≤ c.symm S) :
    (normalizedTrace ((1 - S) * c.symm p)).re ≤ 2*width * (normalizedTrace p).re := by
  have ht := normalizedTrace_mul_re_mono hp.nonneg hh
  rw [mul_smul_comm, (projection_le_iff_mul_eq_left hp hQ).mp hle, normalizedTrace_real_smul] at ht
  rw [c.symm_flip, map_sub, c.symm_one, mul_sub, mul_one, normalizedTrace_sub, Complex.sub_re]
  linarith only [ht]

variable [NeZero d] [NeZero h]

theorem Round.to_layer {c : Channel U tolerance} (b : Round a c) :
    Nonempty (Layer c n) := by
  refine ⟨b.Q, b.proj, b.total, b.energy, b.bounded, b.coverage, c.symm,
    fun P hp hs => c.energy_bound P hp (inv_pos.mpr rad_pos) hs, ?_⟩
  intro i p hp hne hle hr
  have h0 := matrixProjection_trace_re_pos hp hne
  refine test_cost i hp hne (a := a) ?_ (c.symm_pos hp.nonneg) (c.symm_le_one hp.le_one)
    (c.symm_trace p) ?_ ?_
  · have ht := mul_le_mul_of_nonneg_left (half_mass hp (b.proj i) hr) edge_pos.le
    linarith only [ht,b.mass i,mul_nonneg width_pos.le h0.le]
  · have hv := c.variance_nonneg hp
    unfold Channel.variance at hv ⊢
    rw [hp.isIdempotentElem.eq] at hv ⊢
    linarith only [hv]
  · exact (leakage_transfer c hp (b.proj i) hle (b.high i)).trans
      (by linarith only [mul_nonneg width_pos.le h0.le])

end MIPStar.Connes.Refine

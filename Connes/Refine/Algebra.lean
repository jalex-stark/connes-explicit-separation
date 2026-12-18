module

public import Connes.Refine.Bands

@[expose] public section
/-!
# Expectation near the long channel

The assembly below generalizes Lines.Algebra to any radius and budget
satisfying the explicit scalar loss inequality. Its input is the
Gao–Yu–Zhi theorem on class matrix units, via the checked ThomGame.Analysis port.
The dyadic choices at both powers are handled separately.
-/
namespace MIPStar.Connes.Refine

open ThomGame.Analysis Crown
open Lines (gap)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

theorem loss_bound {p q : ℝ} (hp : p ≤ (1/2)^107) (hq : q ≤ p + 2 * rho) :
    113 * Real.sqrt rho + Real.sqrt (2*p) + Real.sqrt q ≤ (1/2)^49 := by
  have h₁ : Real.sqrt rho ≤ (1/2)^57 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num [rho]⟩
  have h₂ : Real.sqrt (2*p) ≤ (1/2)^53 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hp]⟩
  have h₃ : Real.sqrt q ≤ (1/2)^53 := by
    unfold rho at hq
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hp,hq]⟩
  linarith only [h₁,h₂,h₃]

variable {m : ℕ} [NeZero m]

/-- Conditional expectation from the high lines on a retained collection. -/
theorem build {r e w : ℝ} (hr : 0 ≤ r) (hrs : r ≤ 1/1024)
    (hbgt : ∀ {p q : ℝ}, p ≤ w → q ≤ p + 2 * r →
        113 * Real.sqrt r + Real.sqrt (2*p) + Real.sqrt q ≤ e)
    {I : Type*} [Fintype I] [DecidableEq I]
    (F : CMatrix m →CP CMatrix m) (hF : F 1 = 1)
    (ht : ∀ Z, normalizedTrace (F Z) = normalizedTrace Z)
    (hp : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y))
    (E : I → CMatrix m) (he : ∀ i, IsStarProjection (E i)) (hne : ∀ i, E i ≠ 0)
    (ho : Pairwise (fun i j => E i * E j = 0))
    (hb : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
      F (A * X * B) = A * F X * B)
    (hs : matrixScalarMixingError E F.toLinearMap ≤ r^4)
    (S : Finset I) (hm : (normalizedTrace (1 - ∑ i : S, E i.val)).re ≤ w)
    (hbds : ∀ i ∈ S, ∀ j ∈ S, ∀ (a : ℝ) (X : CMatrix m), X ≠ 0 →
      E i * X = X → X * E j = X → F X = (a : ℂ) • X →
      (-r ≤ a ∧ a ≤ r) ∨ (1-r ≤ a ∧ a ≤ 1)) :
    ∃ D : StarSubalgebra ℂ (CMatrix m),
      matrixMixedNorm (F.toLinearMap - matrixTraceProjection D) ≤ e := by
  obtain ⟨o,q,U,hiff,_,_,_,hq,hd,ha,hu,hz,hprod,herr⟩ :=
    exists_matrixALT_class_matrix_units F hF ht hp E he hne ho hb
      r hr hrs hs S hbds
  have hort : Pairwise (fun i j : S => E i.val * E j.val = 0) :=
    fun _ _ h => ho (fun h' => h (Subtype.ext h'))
  obtain ⟨hqsum,_,hloss⟩ := matrixSubprojection_sum_trace_loss (fun i : S => E i.val) q
    (fun i => he i.val) (fun i => (hq i).1) hort (fun i => (hq i).2.1) (2 * r)
    (mul_nonneg (by norm_num) hr) (fun i => (hq i).2.2.2.2)
  have hzero (i j) (hij : o i ≠ o j) : U i j = 0 :=
    by_contra fun h => hij ((hz i j).mp h)
  let D := matrixUnitCompletionAlgebra o U hzero hprod ha
  have heq : (∑ i, U i i) = ∑ i, q i := Finset.sum_congr rfl fun i _ => hd i
  rw [← heq] at hqsum hloss
  have hinv (i j : S) : ∀ X ∈ matrixRectangleSubmodule (E i.val) (E j.val),
      F X ∈ matrixRectangleSubmodule (E i.val) (E j.val) :=
    matrixBimodule_rectangle_invariant (matrixPartitionScalarAlgebra E) F.toLinearMap hb
      (E i.val) (E j.val) (matrixPartitionScalarAlgebra_projection_mem E i.val)
        (matrixPartitionScalarAlgebra_projection_mem E j.val)
  refine ⟨D,le_trans (matrixUnitSpan_completed_expectation_bound F.toLinearMap
    (matrixUCP_hsNorm_le F hF ht) (fun i : S => E i.val) U (fun i => he i.val) hort hu
    hinv (113 * Real.sqrt r) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ?_
    (∑ i, U i i) hqsum D
    (matrixUnitCompletionAlgebra_expectation o U hzero hprod ha)) (hbgt hm hloss)⟩
  intro i j
  apply matrixUCP_unit_or_zero_projection_bound F hF ht hp E he hne i.val j.val (hinv i j)
    r hr hrs hs (hbds i.val i.property j.val j.property)
    (U i j) (hu i j).1 (hu i j).2 ((hz i j).trans (hiff i j).symm)
  by_cases hij : o i = o j
  · rw [(herr i j hij).1]
    exact (herr i j hij).2.2
  · rw [hzero i j hij,map_zero,sub_zero,hsNorm_zero]
    norm_num

private theorem build_power {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)
    (n : ℕ) (hn : steps ≤ n) (S : Finset (Fin P.n))
    (hm : (normalizedTrace (1 - ∑ i : S, P.E i.val)).re ≤ (1/2)^107)
    (hbds : ∀ i ∈ S, ∀ j ∈ S, ∀ (a : ℝ) (X : CMatrix m), X ≠ 0 →
      P.E i * X = X → X * P.E j = X → heat W n X = (a : ℂ) • X →
      (-rho ≤ a ∧ a ≤ rho) ∨ (1-rho ≤ a ∧ a ≤ 1)) :
    ∃ D : StarSubalgebra ℂ (CMatrix m),
      matrixMixedNorm (heat W n - matrixTraceProjection D) ≤ (1/2)^49 :=
  build rho_pos.le rho_small loss_bound (matrixMarkovPowerCP W n) (matrixLazyMarkov_pow_one W n)
    (matrixLazyMarkov_pow_trace W n) (matrixLazyMarkov_pow_pairing W n)
    P.E P.projection hne P.orthogonal (P.markov_pow_bimodule n)
    (mixing P hne n hn) S hm hbds

private theorem steps_le_total : steps ≤ total := by decide +kernel

/-- The long channel is uniformly close in mixed norm to a trace expectation. -/
theorem approximate {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0) (hs : NormalSmooth W) :
    ∃ D : StarSubalgebra ℂ (CMatrix m),
      matrixMixedNorm (heat W total - matrixTraceProjection D) ≤ (1/2)^49 := by
  obtain ⟨S,_,hm,hbds⟩ := retain P hne hs
  exact build_power P hne total steps_le_total S hm hbds

end
end MIPStar.Connes.Refine

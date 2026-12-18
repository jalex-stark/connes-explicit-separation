module

public import Connes.Lines.Bands
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §6. Assemble GYZ's class matrix units and their expectation with
our new spectral and discarded-mass estimates. The assembly adapts
ThomGame.Analysis.MatrixALTPrunedMatrixUnits, MatrixALTCoordinateAlgebra and
MatrixALTFiniteReconstruction. No global idempotence bound is required. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

theorem loss_bound {p q : ℝ} (hp : p ≤ (1/2)^245) (hq : q ≤ p + 2 * rho) :
    113 * Real.sqrt rho + Real.sqrt (2*p) + Real.sqrt q ≤ (1/2)^118 := by
  have h₁ : Real.sqrt rho ≤ (1/2)^126 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by norm_num [rho]⟩
  have h₂ : Real.sqrt (2*p) ≤ (1/2)^122 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hp]⟩
  have h₃ : Real.sqrt q ≤ (1/2)^122 := by
    unfold rho at hq
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [hp,hq]⟩
  linarith only [h₁,h₂,h₃]

variable {m : ℕ} [NeZero m]

/-- Conditional expectation from the high lines on a retained collection. -/
theorem build {I : Type*} [Fintype I] [DecidableEq I]
    (F : CMatrix m →CP CMatrix m) (hF : F 1 = 1)
    (ht : ∀ Z, normalizedTrace (F Z) = normalizedTrace Z)
    (hp : ∀ X Y, normalizedTrace (star (F X) * Y) = normalizedTrace (star X * F Y))
    (E : I → CMatrix m) (he : ∀ i, IsStarProjection (E i)) (hne : ∀ i, E i ≠ 0)
    (ho : Pairwise (fun i j => E i * E j = 0))
    (hb : ∀ A X B, A ∈ matrixPartitionScalarAlgebra E → B ∈ matrixPartitionScalarAlgebra E →
      F (A * X * B) = A * F X * B)
    (hs : matrixScalarMixingError E F.toLinearMap ≤ rho^4)
    (S : Finset I) (hm : (normalizedTrace (1 - ∑ i : S, E i.val)).re ≤ (1/2)^245)
    (hbds : ∀ i ∈ S, ∀ j ∈ S, ∀ (a : ℝ) (X : CMatrix m), X ≠ 0 →
      E i * X = X → X * E j = X → F X = (a : ℂ) • X →
      (-rho ≤ a ∧ a ≤ rho) ∨ (1-rho ≤ a ∧ a ≤ 1)) :
    ∃ D : StarSubalgebra ℂ (CMatrix m),
      matrixMixedNorm (F.toLinearMap - matrixTraceProjection D) ≤ (1/2)^118 := by
  obtain ⟨o,q,U,hiff,_,_,_,hq,hd,ha,hu,hz,hprod,herr⟩ :=
    exists_matrixALT_class_matrix_units F hF ht hp E he hne ho hb
      rho rho_pos.le rho_small hs S hbds
  have hort : Pairwise (fun i j : S => E i.val * E j.val = 0) :=
    fun _ _ h => ho (fun h' => h (Subtype.ext h'))
  obtain ⟨hqsum,_,hloss⟩ := matrixSubprojection_sum_trace_loss (fun i : S => E i.val) q
    (fun i => he i.val) (fun i => (hq i).1) hort (fun i => (hq i).2.1) (2 * rho)
    (mul_nonneg (by norm_num) rho_pos.le) (fun i => (hq i).2.2.2.2)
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
    hinv (113 * Real.sqrt rho) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ?_
    (∑ i, U i i) hqsum D
    (matrixUnitCompletionAlgebra_expectation o U hzero hprod ha)) (loss_bound hm hloss)⟩
  intro i j
  apply matrixUCP_unit_or_zero_projection_bound F hF ht hp E he hne i.val j.val (hinv i j)
    rho rho_pos.le rho_small hs (hbds i.val i.property j.val j.property)
    (U i j) (hu i j).1 (hu i j).2 ((hz i j).trans (hiff i j).symm)
  by_cases hij : o i = o j
  · rw [(herr i j hij).1]
    exact (herr i j hij).2.2
  · rw [hzero i j hij,map_zero,sub_zero,hsNorm_zero]
    norm_num

private theorem build_power {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)
    (n : ℕ) (hn : steps ≤ n) (S : Finset (Fin P.n))
    (hm : (normalizedTrace (1 - ∑ i : S, P.E i.val)).re ≤ (1/2)^245)
    (hbds : ∀ i ∈ S, ∀ j ∈ S, ∀ (a : ℝ) (X : CMatrix m), X ≠ 0 →
      P.E i * X = X → X * P.E j = X → heat W n X = (a : ℂ) • X →
      (-rho ≤ a ∧ a ≤ rho) ∨ (1-rho ≤ a ∧ a ≤ 1)) :
    ∃ D : StarSubalgebra ℂ (CMatrix m),
      matrixMixedNorm (heat W n - matrixTraceProjection D) ≤ (1/2)^118 :=
  build (matrixMarkovPowerCP W n) (matrixLazyMarkov_pow_one W n)
    (matrixLazyMarkov_pow_trace W n) (matrixLazyMarkov_pow_pairing W n)
    P.E P.projection hne P.orthogonal (P.markov_pow_bimodule n)
    (mixing P hne n hn) S hm hbds

private theorem steps_le_total : steps ≤ total := by decide +kernel

/-- The long channel is uniformly close in mixed norm to a trace expectation. -/
theorem approximate {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0) (hs : Twins.NormalSmooth W) :
    ∃ D : StarSubalgebra ℂ (CMatrix m),
      matrixMixedNorm (heat W total - matrixTraceProjection D) ≤ (1/2)^118 := by
  obtain ⟨S,_,hm,hbds⟩ := retain P hne hs
  exact build_power P hne total steps_le_total S hm hbds

#print axioms build
#print axioms approximate

end
end MIPStar.Connes.Lines

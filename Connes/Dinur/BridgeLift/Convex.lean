import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Exact quadrature for any finite family of continuous real functions on the unit interval. -/

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeLift
open Set MeasureTheory
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Carathéodory gives a bounded union of continuous images of compact sets. -/
theorem compact_hull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let N := Module.finrank ℝ E + 2
  let S : Fin N → Set E := fun n =>
    (fun p : (Fin n.val → ℝ) × (Fin n.val → E) => ∑ i, p.1 i • p.2 i) ''
    (stdSimplex ℝ (Fin n.val) ×ˢ Set.pi univ (fun _ : Fin n.val => s))
  have hc (n : Fin N) : IsCompact (S n) := by
    exact ((isCompact_stdSimplex (Fin n.val)).prod
      (isCompact_univ_pi (fun _ : Fin n.val => hs))).image (by fun_prop)
  have he : convexHull ℝ s = ⋃ n, S n := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, fi, z, w, hzs, ha, hw, hw1, hwz⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hb : Fintype.card ι < N :=
        Nat.lt_succ_of_le (ha.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1))
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨⟨Fintype.card ι, hb⟩, (w ∘ e, z ∘ e), ?_, ?_⟩
      · exact ⟨⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hw1⟩,
          fun i _ => hzs ⟨e i, rfl⟩⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hwz
    · intro hx
      obtain ⟨n, ⟨w,z⟩, ⟨hw,hz⟩, hwz⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2 (fun i => hz i (mem_univ i)) hwz
  rw [he]
  exact isCompact_iUnion hc

variable {κ : Type} [Fintype κ]

/-- No closure is needed. One collection of nodes integrates all coordinates. -/
theorem finite_integral (f : ℝ → κ → ℝ) (hc : ContinuousOn f (Icc 0 1)) :
    ∃ (n : ℕ) (w x : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧ (∀ j, x j ∈ Icc 0 1) ∧
      ∀ i, (∑ j, w j * f (x j) i) = ∫ u in (0 : ℝ)..1, f u i := by
  classical
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure μ := by
    constructor
    simp [μ, Real.volume_Ioc]
  have hi : Integrable f μ :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have ha : ∀ᵐ u ∂μ, f u ∈ convexHull ℝ (f '' Icc 0 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
    exact subset_convexHull ℝ _ ⟨u, Ioc_subset_Icc_self hu, rfl⟩
  have hm := (convex_convexHull ℝ _).integral_mem
    (compact_hull (isCompact_Icc.image_of_continuousOn hc)).isClosed ha hi
  obtain ⟨J, fj, w, z, hw, _, hz, hs⟩ := mem_convexHull_iff_exists_fintype.mp hm
  choose x hx hz' using hz
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, w ∘ e, x ∘ e, fun j => hw (e j), fun j => hx (e j), ?_⟩
  intro i
  have he := congrFun ((e.sum_comp (fun j => w j • z j)).trans hs) i
  rw [eval_integral (integrable_pi_iff.mp hi) i] at he
  rw [intervalIntegral.integral_of_le zero_le_one]
  simpa only [Function.comp_apply, hz', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he

#print axioms compact_hull
#print axioms finite_integral

end MIPStar.Connes.Dinur.BridgeLift

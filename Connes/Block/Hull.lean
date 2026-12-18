module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
/-! Compactness for finite covariance averaging in NORMALIZATION.md §6.1. -/
namespace MIPStar.Connes.Block

open Module Set
noncomputable section

/-- A compact subset of a finite-dimensional real space has compact convex hull.
Carathéodory bounds the required simplex dimensions, so the hull is a finite union. -/
theorem compact_hull {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {s : Set X} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let f (n : ℕ) (p : stdSimplex ℝ (Fin n) × (Fin n → s)) :=
    ∑ i, p.1.val i • (p.2 i).val
  have eq : convexHull ℝ s =
      ⋃ n : Fin (finrank ℝ X + 2), range (f n.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,hi,z,w,hz,ha,hw,hsum,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let n := Fintype.card ι
      have hn : n < finrank ℝ X + 2 :=
        Nat.lt_succ_of_le (ha.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le _) 1))
      let e := (Fintype.equivFin ι).symm
      have hw' : (fun i : Fin n => w (e i)) ∈ stdSimplex ℝ (Fin n) :=
        ⟨fun i => (hw _).le, (Equiv.sum_comp e w).trans hsum⟩
      exact mem_iUnion.mpr ⟨⟨n,hn⟩,
        ⟨⟨_,hw'⟩,fun i => ⟨z (e i),hz (mem_range_self _)⟩⟩,
        (Equiv.sum_comp e (fun i => w i • z i)).trans he⟩
    · intro hx
      obtain ⟨n,⟨w,z⟩,rfl⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w.val (fun i => (z i).val)
        w.property.1 w.property.2 (fun i => (z i).property) rfl
  rw [eq]
  apply isCompact_iUnion
  intro n
  apply isCompact_range
  unfold f
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

#print axioms compact_hull

end
end MIPStar.Connes.Block

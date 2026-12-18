module

public import Connes.Lines.Pool

@[expose] public section
/-! FINITE2.md §6. Use the actual matching from GYZ.FinitePairMatching.
The oriented rectangles have pairwise orthogonal initial and final supports. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ}

variable [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}

/-- Discarded endpoints have total relative mass at most 2⁻²⁴⁵. -/
theorem matching (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)
    (hs : Twins.NormalSmooth W) :
    ∃ B : Finset (Fin P.n), (∑ i ∈ B, (normalizedTrace (P.E i)).re) ≤ (1/2)^245 ∧
      ∀ i ∉ B, ∀ j ∉ B, ¬ Bad P i j := by
  obtain ⟨M,hm,hc⟩ := exists_finitePairMatching_cover (Bad P)
  refine ⟨finiteMatchingVertices M,?_,?_⟩
  · have hw (e : M) := witness P hne (hm.1 e.val e.property).1
    choose X U V hw using hw
    have hl : Pairwise (fun e f : M => P.E e.val.1 * P.E f.val.1 = 0) :=
      fun _ _ h => P.orthogonal (fun h' => h (finitePairMatching_fst_injective hm h'))
    have hr : Pairwise (fun e f : M => P.E e.val.2 * P.E f.val.2 = 0) :=
      fun _ _ h => P.orthogonal (fun h' => h (finitePairMatching_snd_injective hm h'))
    have h := many hs (fun e : M => P.E e.val.1) (fun e : M => P.E e.val.2)
      X U V (fun e => P.projection e.val.1)
      (fun e => P.projection e.val.2) hl hr hw
    rw [finitePairMatching_endpoint_weight hm]
    rw [← sum_coe_sort M (fun e => (normalizedTrace (P.E e.1)).re +
      (normalizedTrace (P.E e.2)).re)]
    exact h
  · intro i hi j hj hab
    have hij : i ≠ j := by
      rintro rfl
      exact not_bad_diag P hne i hab
    exact (hc i j hab hij).elim hi hj

#print axioms matching

end
end MIPStar.Connes.Lines

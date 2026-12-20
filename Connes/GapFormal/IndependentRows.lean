import Connes.GapFormal.InformationGrid

/-! Dinur/paper/costdirections.tex. A full-column-rank matrix has
a set of rows of any size up to that rank, on which the evaluation
map is onto. Index the rows without adding information to a prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Matrix

/-- Select as many rows as required up to the column rank and realize arbitrary values there
(sec:directions). -/
theorem select {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (M : Matrix A B F) (h : LinearIndependent F M.col)
    (k : Fintype.card C ≤ Fintype.card B) :
    ∃ p : C ↪ A, Function.Surjective (fun c : B → F => fun i => (M *ᵥ c) (p i)) := by
  obtain ⟨T,t,ht,e,b⟩ := exists_linearIndependent' F M.row
  letI := Fintype.ofInjective t ht
  have r : M.rank = Fintype.card B := by
    rw [← rank_transpose]
    exact LinearIndependent.rank_matrix (M:=Mᵀ) (by simpa using h)
  have z : Fintype.card B = Fintype.card T := by
    rw [← r,rank_eq_finrank_span_row,← e]
    exact finrank_span_eq_card b
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (k.trans_eq z)
  let p := i.trans (⟨t,ht⟩ : T ↪ A)
  let N := M.submatrix p id
  have hN : LinearIndependent F N.row := b.comp i i.injective
  have full : Function.Surjective N.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hN.rank_matrix
  exact ⟨p,full⟩

open Lists Adjacent

/-- Choose grid positions encoding every record by a legal label (sec:directions). -/
theorem capacity [Fintype F] (s : Fin 18 ↪ F) (E : Fin 15 ↪ F)
    (q : Fintype.card F = 2^18) : ∃ p, Capacity s E p := by
  have k : Fintype.card Cell ≤ Fintype.card Exponent := by
    rw [Adjacent.count,Fintype.card_fin]
    decide
  obtain ⟨p,hp⟩ := select _ (free E s q) k
  refine ⟨p,fun v => ?_⟩
  obtain ⟨c,rfl⟩ := hp v
  exact ⟨⟨_,combine legal c⟩,rfl⟩

#print axioms select
#print axioms capacity
end MIPStar.GapFormal.ScalePrice.Codes

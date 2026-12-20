import Connes.GapFormal.PlaneGlue

/-! costlines.tex. Written grid equations imply polynomial identities on both axes. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


variable [Fintype F] (u v : F → F[X])
    (hu : ∀ y, (u y).natDegree ≤ n) (hv : ∀ x, (v x).natDegree ≤ m)
    (e : ∀ x y, (u y).eval x = (v x).eval y)

omit [Fintype F] in
include hv e in
/-- Compatibility on the grid also recovers each column (sec:planes). -/
lemma glue_col (E : Fin (m+1) ↪ F) (x : F) : row (swap (glue E u)) x = v x := by
  have k := (row_degree (swap (glue E u)) x).trans
    ((dx_swap _).le.trans (glue_deg_y E u))
  apply eq_of_degrees_lt_of_eval_index_eq univ E.injective.injOn
  · apply degree_small
    rw [card_univ,Fintype.card_fin]
    omega
  · apply degree_small
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (hv x)
  intro i _
  rw [swap_eval,glue_row,e]

include hu hv e in
/-- Construct a common bounded polynomial for agreeing rows and columns (sec:planes). -/
theorem common (hn : n < Fintype.card F) (hm : m < Fintype.card F) :
    ∃ H : F[X][Y], dx H ≤ n ∧ dy H ≤ m ∧
      (∀ y, row H y = u y) ∧ (∀ x, row (swap H) x = v x) := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (m+1)) ≤ Fintype.card F by rw [Fintype.card_fin]; omega)
  refine ⟨glue E u,glue_deg_x E u hu,glue_deg_y E u,fun y => ?_,glue_col u v hv e E⟩
  apply same (((row_degree _ _).trans (glue_deg_x E u hu)).trans_lt hn) ((hu y).trans_lt hn)
  intro x
  rw [← swap_eval,glue_col u v hv e E,e]

#print axioms common
end MIPStar.GapFormal.ScalePrice.Plane

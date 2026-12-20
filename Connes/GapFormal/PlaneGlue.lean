import Connes.GapFormal.PlaneLocator

/-! costlines.tex. Interpolating polynomial-valued data in the second axis. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


variable (E : Fin (m+1) ↪ F) (u : F → F[X])

/-- Interpolate polynomial rows in the second coordinate (sec:planes). -/
def glue : F[X][Y] :=
  ∑ i, C (u (E i))*(Lagrange.basis univ E i).map C

/-- Control the degree in the interpolation variable (sec:planes). -/
lemma glue_deg_y : dy (glue E u) ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine natDegree_map_le.trans ?_
  rw [Lagrange.natDegree_basis E.injective.injOn (mem_univ _),card_univ,Fintype.card_fin]
  omega

/-- Interpolation preserves the degree bound on the supplied rows (sec:planes). -/
lemma glue_deg_x (h : ∀ y, (u y).natDegree ≤ n) : dx (glue E u) ≤ n := by
  rw [dx,glue,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_mul,swap_C,swap_map_C]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,add_zero]
  exact natDegree_map_le.trans (h _)

/-- Recover the prescribed row at each interpolation node (sec:planes). -/
lemma glue_row (i : Fin (m+1)) : row (glue E u) (E i) = u (E i) := by
  simp only [row,glue,eval_finset_sum,eval_mul,eval_C,eval_map_apply]
  rw [sum_eq_single i]
  · rw [Lagrange.eval_basis_self E.injective.injOn (mem_univ _),map_one,mul_one]
  · intro j _ h
    rw [Lagrange.eval_basis_of_ne h (mem_univ _),map_zero,mul_zero]
  · simp

#print axioms glue_deg_x
#print axioms glue_row
end MIPStar.GapFormal.ScalePrice.Plane

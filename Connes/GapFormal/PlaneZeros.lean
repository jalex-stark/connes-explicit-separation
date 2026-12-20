import Connes.GapFormal.PlaneSwap

/-! costlines.tex, lem:planes. The number of identically zero slices. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


/-- Convert a natural degree bound to a polynomial degree bound (lem:planes). -/
lemma degree_small {R : Type} [CommRing R] {p : R[X]} (h : p.natDegree < n) :
    p.degree < ↑n := degree_le_natDegree.trans_lt (by exact_mod_cast h)

/-- A polynomial with too many zero rows vanishes (lem:planes). -/
lemma rows_zero (S : Finset F) (p : F[X][Y]) (h : dy p < #S)
    (e : ∀ y ∈ S, row p y = 0) : p = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero S
    (C_injective (R:=F)).injOn (degree_small h) e

variable [Fintype F]

/-- Parameters at which the entire row vanishes (lem:planes). -/
def killed (p : F[X][Y]) := univ.filter fun y => row p y = 0

/-- Count the zero rows of a nonzero polynomial (lem:planes). -/
lemma killed_le {p : F[X][Y]} (h : p ≠ 0) : #(killed p) ≤ dy p := by
  by_contra! k
  exact h (rows_zero (killed p) p k (fun _ u => (mem_filter.mp u).2))

/-- Sufficiently many equal rows identify two bounded polynomials (lem:planes). -/
lemma rows_equal {p q : F[X][Y]} (hp : dy p < Fintype.card F)
    (hq : dy q < Fintype.card F) (h : ∀ y, row p y = row q y) : p = q := by
  rw [← sub_eq_zero]
  refine rows_zero univ _ ?_ ?_
  · rw [card_univ]
    exact natDegree_sub_le _ _ |>.trans_lt (max_lt hp hq)
  · intro y _
    rw [row,eval_sub,sub_eq_zero]
    exact h y

/-- Evaluation on the whole field identifies short univariate polynomials (lem:planes). -/
lemma same {p q : F[X]} (hp : p.natDegree < Fintype.card F)
    (hq : q.natDegree < Fintype.card F) (h : ∀ x, p.eval x = q.eval x) : p = q :=
  eq_of_degrees_lt_of_eval_finset_eq univ (degree_small (by rwa [card_univ]))
    (degree_small (by rwa [card_univ])) (fun x _ => h x)

#print axioms killed_le
#print axioms rows_equal
end MIPStar.GapFormal.ScalePrice.Plane

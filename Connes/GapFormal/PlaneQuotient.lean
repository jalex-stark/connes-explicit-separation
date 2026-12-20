import Connes.GapFormal.PlaneDimension

/-! costprofile.tex. Recover polynomial slices by dividing by the constant denominator. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

/-- A nonzero polynomial of zero bidegree is a nonzero field constant (prop:collision). -/
lemma constant (h : P ≠ 0) (x : dx P = 0) (y : dy P = 0) :
    ∃ k : F, k ≠ 0 ∧ P = C (C k) := by
  obtain ⟨p,e⟩ : ∃ p : F[X], P = C p := ⟨_,eq_C_of_natDegree_eq_zero y⟩
  have v := row_degree P 0
  rw [x,e,row,eval_C] at v
  have t := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero v)
  have u := e.trans (congrArg C t)
  refine ⟨_,?_,u⟩
  intro i
  rw [i,map_zero,map_zero] at u
  exact h u

/-- Divide each numerator row by the constant denominator (prop:collision). -/
def quotient (J : F[X][Y]) (k y : F) := C k⁻¹ * row J y

/-- The quotient rows have the required degree bound (prop:collision). -/
lemma quotient_degree (h : dx J ≤ d) (k : F) : Bounds d (quotient J k) := by
  intro y
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (row_degree J y).trans h

/-- On an unexceptional row the quotient gives the proposed answer (prop:collision). -/
lemma good_row {r : F → F[X]} {k : F} (hk : k ≠ 0)
    (h : Agrees (G*C (C k)) (G*J) r) {y : F} (e : row G y ≠ 0) :
    quotient J k y = r y := by
  rw [quotient,reduce_row h e,row,eval_C,← mul_assoc,← map_mul,inv_mul_cancel₀ hk,
    map_one,one_mul]

/-- The two quotient orientations agree at every cell (prop:collision). -/
lemma compatible (J : F[X][Y]) (k x y : F) :
    (quotient J k y).eval x = (quotient (swap J) k x).eval y := by
  simp only [quotient,eval_mul,eval_C,swap_eval]

#print axioms constant
#print axioms good_row
end MIPStar.GapFormal.ScalePrice.Plane

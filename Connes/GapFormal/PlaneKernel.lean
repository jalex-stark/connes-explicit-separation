import Connes.GapFormal.PlaneDegrees

/-! costlines.tex, lem:planes. Injectivity after cancellation without a resultant. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

/-- The bounded linear combination of the coprime pair has trivial kernel (lem:planes). -/
lemma kernel (p : P ≠ 0) (c : IsRelPrime P J) {U V : F[X][Y]}
    (u : dx U < width P J d+d) (v : dx V < width P J d) (h : U*P+V*J = 0) :
    U = 0 ∧ V = 0 := by
  have e : V*J = -(U*P) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have i : P ∣ V := c.dvd_of_dvd_mul_right (by
    rw [e]
    exact dvd_neg.mpr (dvd_mul_left _ _))
  by_cases z : V = 0
  · rw [z,zero_mul,add_zero] at h
    exact ⟨(mul_eq_zero.mp h).resolve_right p,z⟩
  have t := x_dvd i z
  unfold width at v u
  have k : J ≠ 0 := by
    intro r
    rw [r] at v
    have s : dx (0 : F[X][Y]) = 0 := by rw [dx,map_zero,natDegree_zero]
    omega
  have y : U ≠ 0 := by
    intro r
    rw [r,zero_mul,zero_add] at h
    exact mul_ne_zero z k h
  have w : J ∣ U := c.symm.dvd_of_dvd_mul_right (by
    rw [eq_neg_of_add_eq_zero_left h]
    exact dvd_neg.mpr (dvd_mul_left _ _))
  have j := x_dvd w y
  omega

/-- Bound the second degree of the same linear combination (lem:planes). -/
lemma height_product {U V : F[X][Y]} (u : dy U + height P J d < n)
    (v : dy V + (height P J d+d) < n) : dy (U*P+V*J) < n := by
  refine natDegree_add_le _ _ |>.trans_lt (max_lt
    (natDegree_mul_le.trans_lt ?_) (natDegree_mul_le.trans_lt ?_))
  all_goals unfold height dy at u v; omega

#print axioms kernel
#print axioms height_product
end MIPStar.GapFormal.ScalePrice.Plane

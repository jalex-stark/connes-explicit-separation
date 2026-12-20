import Connes.GapFormal.PlaneCancel

/-! costprofile.tex. Allow the numerator to determine the effective width or height. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

/-- A nonzero polynomial remains nonzero under variable exchange (prop:collision). -/
lemma swapped {p : F[X][Y]} (h : p ≠ 0) : swap p ≠ 0 :=
  (map_ne_zero_iff _ swap.injective).mpr h

/-- Account for the canceled factor in the remaining height bound (prop:collision). -/
lemma height_le (g : G ≠ 0) (p : P ≠ 0) (h : dy (G*P) ≤ b) (j : dy (G*J) ≤ b+d) :
    dy G + height P J d ≤ b := by
  unfold height dy at *
  rw [natDegree_mul g p] at h
  by_cases z : J = 0
  · rw [z,natDegree_zero]
    omega
  rw [natDegree_mul g z] at j
  omega

/-- Account for the canceled factor in the remaining width bound (prop:collision). -/
lemma width_le (g : G ≠ 0) (p : P ≠ 0) (h : dx (G*P) ≤ a) (j : dx (G*J) ≤ a+d) :
    dx G + width P J d ≤ a := by
  rw [← flip_height]
  refine height_le (swapped g) (swapped p) ?_ ?_
  · rw [← map_mul]; exact h
  · rw [← map_mul]; exact j

/-- Divisibility bounds first degrees for a nonzero multiple (prop:collision). -/
lemma x_dvd {U V : F[X][Y]} (h : U ∣ V) (v : V ≠ 0) : dx U ≤ dx V :=
  natDegree_le_of_dvd (map_dvd swap h) (swapped v)

/-- Zero effective width bounds both first degrees (prop:collision). -/
lemma width_zero (h : width P J d = 0) : dx P = 0 ∧ dx J ≤ d := by
  unfold width at h
  omega

/-- Zero effective height bounds both second degrees (prop:collision). -/
lemma height_zero (h : height P J d = 0) : dy P = 0 ∧ dy J ≤ d := by
  unfold height at h
  omega

#print axioms width_le
#print axioms height_le
end MIPStar.GapFormal.ScalePrice.Plane

import Connes.GapFormal.PlaneCriterion

/-! costprofile.tex. Slice count applied once in each orientation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

variable {P J G : F[X][Y]}

variable [Fintype F] {r c : F → F[X]}

/-- Derive the width inequality by counting the encoded row data (prop:collision). -/
theorem dimension (g : G ≠ 0) (p : P ≠ 0) (k : IsRelPrime P J)
    (hr : Bounds d r) (u : Agrees (G*P) (G*J) r)
    (i : dy G + height P J d ≤ b) (h : b+d < Fintype.card F) :
    width P J d*Fintype.card F ≤ width P J d*b + width P J d*height P J d +
      d*(width P J d+height P J d) := by
  rcases Nat.eq_zero_or_pos (width P J d) with z|z
  · rw [z,zero_mul]; exact Nat.zero_le _
  have j : height P J d+d < Fintype.card F := by omega
  exact simplify_count j ((Nat.add_le_add_right (killed_le g) _).trans i)
    (count (encode_inj p k u hr z j))

/-- Use the comparison in both orientations to eliminate width and height (prop:collision). -/
theorem two_axes (g : G ≠ 0) (p : P ≠ 0) (k : IsRelPrime P J)
    (hr : Bounds d r) (hc : Bounds d c) (u : Agrees (G*P) (G*J) r)
    (v : Agrees (swap (G*P)) (swap (G*J)) c)
    (i : dx G + width P J d ≤ a) (j : dy G + height P J d ≤ b)
    (h : Margin (Fintype.card F) a b d) :
    width P J d = 0 ∧ height P J d = 0 := by
  rw [map_mul,map_mul] at v
  have l := dimension (swapped g) (swapped p) (flip_prime k) hc v
    (b:=a) (by rw [flip_height]; exact i) (by have t := h.short; omega)
  rw [flip_width,flip_height] at l
  exact vanish h (by omega) (dimension g p k hr u j h.tall) l

#print axioms dimension
#print axioms two_axes
end MIPStar.GapFormal.ScalePrice.Plane

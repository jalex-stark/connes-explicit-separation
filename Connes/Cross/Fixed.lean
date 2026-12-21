import Connes.Cross.Registers

/-! An approximate signed eigenvector. These estimates are local to a
rectangular component of the state. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k : ℕ} {T X Y Z W : Rect d k}
  {a b c : ℝ} {p q u : U d} {v : U k}

def Fixed (X : Rect d k) (a : ℝ) (p : U d) := Square.Close a (L p X) X

theorem inner_neg (u : U d) (X : Rect d k) : L u (-X) = -(L u X) :=
  Matrix.mul_neg _ _

theorem inner_mat (u : U d) (X : Rect d k) (B : M k) :
    L u (X*B) = L u X * B := (Matrix.mul_assoc _ _ _).symm

namespace Fixed

theorem mono (h : Fixed X a p) (m : a ≤ b) : Fixed X b p := le_trans h m

theorem mul (h : Fixed X a p) (g : Fixed X b q) : Fixed X (b+a) (p*q) := by
  rw [Fixed,L_mul]
  exact (Square.Close.L g p).trans h

theorem replace (h : Fixed X a p) (g : AtVec X b q p) : Fixed X (b+a) q :=
  Square.Close.trans g h

theorem move (h : Fixed X a p) (g : Square.Close b Y X) : Fixed Y (b+a+b) p :=
  ((g.L p).trans h).trans g.symm

theorem of_negative (h : Fixed X a (-p)) : Square.Close a (L p X) (-X) := by
  rw [Fixed,L_neg] at h
  simpa only [neg_neg] using Square.Close.neg h

theorem through (h : Fixed X a p) (g : AtVec X b (p*u) (u*p)) :
    Fixed (L u X) (b+a) p := by
  rw [AtVec,L_mul,L_mul] at g
  exact Square.Close.trans g (Square.Close.L h u)

theorem cancel (h : Fixed (L u X) a p) (g : AtVec X b (p*u) (u*p)) :
    Fixed X (b+a) p := by
  rw [AtVec,L_mul,L_mul] at g
  have t := (g.symm.trans h).L u⁻¹
  rwa [← L_mul,← L_mul u⁻¹ u X,inv_mul_cancel,L_one,L_one] at t

theorem rproj {E : M k} (h : Fixed X a p) (u : IsStarProjection E) :
    Fixed (X*E) a p := by
  rw [Fixed,inner_mat]
  exact Square.Close.rproj h u

theorem vanish (h : Fixed X a (-p)) :
    Square.Close a (X+L p X) 0 := by
  rw [Square.Close,sub_zero,add_comm]
  have u := h.of_negative
  rwa [Square.Close,sub_neg_eq_add] at u

end Fixed
end
end MIPStar.Connes.Cross

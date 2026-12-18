module

public import Connes.Cross.Registers

@[expose] public section
/-! An approximate signed eigenvector. These estimates are local to a
rectangular component of the state. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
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

theorem change_sign (h : Fixed X a p) : Fixed (-X) a p := by
  rw [Fixed,inner_neg]
  exact Square.Close.neg h

theorem of_negative (h : Fixed X a (-p)) : Square.Close a (L p X) (-X) := by
  rw [Fixed,L_neg] at h
  simpa only [neg_neg] using Square.Close.neg h

theorem proj {P : M d} (e : IsStarProjection P) (h : Fixed X a (sign e)) :
    Square.Close a (P*X) X := by
  have n := (rectHSNorm_nonneg _ _).trans h
  have z := Square.Close.add h (Square.Close.refl X)
  rw [sign_L,sub_add_cancel] at z
  exact doubled z (by linarith)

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

theorem right (h : Fixed X a p) (v : U k) : Fixed (R v X) a p := by
  rw [Fixed,LR]
  exact Square.Close.R h _

theorem vanish (h : Fixed X a (-p)) :
    Square.Close a (X+L p X) 0 := by
  rw [Square.Close,sub_zero,add_comm]
  have u := h.of_negative
  rwa [Square.Close,sub_neg_eq_add] at u

/-- Projecting a partial relation to the initial corner.
Here X,Y,Z,W stand for Q,QP,R,RP on that corner. -/
theorem fourth (f : Square.Close b (X+Y) (Z+W))
    (hx : Fixed X a (-p)) (hy : Fixed Y a (-q))
    (hz : Fixed Z a p) (hw : Fixed W a (-p))
    (g : AtVec Y c (q*p) (p*q)) :
    Fixed Z (4*a+2*b+(a+a+c)) (-q) := by
  have z := hz
  unfold Fixed at z
  have m := (Square.Close.refl Z).add z
  have s := f.add (f.L p)
  rw [add_L,add_L,add_add_add_comm X,add_add_add_comm Z] at s
  have u := hx.vanish.add (Square.Close.refl (Y+L p Y))
  have t := m.add hw.vanish
  rw [zero_add] at u
  rw [add_zero] at t
  have eq := (u.symm.trans s).trans t
  have k := hy.of_negative
  have l := k.L p
  rw [inner_neg] at l
  rw [AtVec,L_mul,L_mul] at g
  have w := k.add (g.trans l)
  rw [← neg_add,← add_L] at w
  have j := (((eq.symm.L q).trans w).trans eq.neg).neg
  rw [add_L,neg_neg,neg_add] at j
  rw [Fixed,L_neg]
  have na := (rectHSNorm_nonneg _ _).trans hx
  have nb := (rectHSNorm_nonneg _ _).trans f
  have nc := (rectHSNorm_nonneg _ _).trans g
  exact doubled j (by linarith)

end Fixed
end
end MIPStar.Connes.Cross

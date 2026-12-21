import Connes.Cross.Fixed
import Deprecated.Connes.Cross.Registers

/-! Declarations formerly in `Connes.Cross.Fixed` that no main theorem uses. -/

/-! An approximate signed eigenvector. These estimates are local to a
rectangular component of the state. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k : ℕ} {T X Y Z W : Rect d k}
  {a b c : ℝ} {p q u : U d} {v : U k}

namespace Fixed

theorem change_sign (h : Fixed X a p) : Fixed (-X) a p := by
  rw [Fixed,inner_neg]
  exact Square.Close.neg h

theorem proj {P : M d} (e : IsStarProjection P) (h : Fixed X a (sign e)) :
    Square.Close a (P*X) X := by
  have n := (rectHSNorm_nonneg _ _).trans h
  have z := Square.Close.add h (Square.Close.refl X)
  rw [sign_L,sub_add_cancel] at z
  exact doubled z (by linarith)

theorem right (h : Fixed X a p) (v : U k) : Fixed (R v X) a p := by
  rw [Fixed,LR]
  exact Square.Close.R h _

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

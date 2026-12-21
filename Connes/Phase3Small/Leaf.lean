import Connes.Phase3Small.MastDelivery

/-! A relocated row can borrow its second pin from two complementary
slices of old columns. The reverse corner uses a unitary partner. -/
namespace MIPStar.Connes.Phase3Small.Leaf
open Square Matrix Weft AltPort
open Tide (slim slim_proj)
open Harbor (Rates hitCost matchCost alice bob)
open Loft (select selected)
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
   {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
   {T : Rect d k} {δ a b c₀ : ℝ}

theorem opposite (P : Obs d) (i : J) : (select P i false).P false = part P i true := by
  have h : (select P i false).P false = 1 - (select P i false).P true :=
    Phase3Gap.complement _ true
  rw [h,selected,Phase3Weft.complement,sub_sub_cancel]

theorem turn (P R : Obs d) (Q : Obs k) (i j : J) {W : U k}
    (f : Square.Close a (part P i true*T) (T*part Q i true))
    (g : Step (2*b) T T (Clip.reflect ((slim R j).proj true)) W)
    (h : Square.Close c₀ (part R j true*(T*part Q i true)) (T*part Q i true*part Q j true)) :
    size (Phase3Weft.comm P R i j T)^2 ≤ (a+c₀)^2+(a+c₀+a+b)^2 := by
  have m := Sweep.corner (slim P i) (slim R j) (slim Q j) (A:=part Q i true) (a:=a) (c:=c₀) (T:=T)
    (by simpa only [slim_proj] using f) (by simpa only [slim_proj] using h)
  have e : Square.Close a ((select P i false).P true*T) (T*(select Q i false).P true) := by
    rw [selected,selected,Phase3Weft.complement,Phase3Weft.complement,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Square.Close,sub_sub_sub_cancel_left]
    exact f.symm
  have z := Dock.other (select P i false) (slim R j) (Dock.shift _ _ e) g
    (c:=a+c₀) (by simpa only [selected,opposite,slim_proj] using m)
  rw [show a+c₀+2*a/2+2*b/2 = a+c₀+a+b by ring] at z
  simp only [selected,opposite,slim_proj] at m z
  have q := Sweep.split (T:=T) (slim P i) (slim R j)
  simp only [slim_proj] at q
  exact q.le.trans (add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) m 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) z 2))

#print axioms turn
end
end MIPStar.Connes.Phase3Small.Leaf

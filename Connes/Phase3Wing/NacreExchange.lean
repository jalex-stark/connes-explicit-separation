import Connes.Phase3Wing.NacreLaunch

/-! A comparison on a selector half transports the second
anticommutation to that half. A sign interchanging the two halves
while commuting with both words then gives the full estimate. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 32768
variable {d k : ℕ} {δ : ℝ} {T : Rect d k} {a p b t g s x y : U d} {u v z w : U k}

theorem opposite_half (ma : Step (80*δ) T T a u) (ms : Step (80*δ) T T s v)
    (ca : Slide T (16384*δ) s a false) (ct : Slide T (1000000*δ) s t true)
    (e : Square.Close (11200000*δ) (L g (T+L a T)) (L t (T+L a T))) (n : 0 ≤ δ) :
    Square.Close (24500000*δ) (L (s*g) (T+L a T)) (-(L (g*s) (T+L a T))) := by
  have f := (show Square.Close _ _ _ from ms).add (Twine.even ca ms)
  rw [← add_L,← Twine.radd] at f
  have l := f.L g
  have r := f.L t
  rw [LR] at l r
  have j := (l.trans (e.R v)).trans r.symm
  have k : Square.Close (2000160*δ) (L s (L t (T+L a T))) (-(L t (L s (T+L a T)))) := by
    have i := (show AtVec T _ (s*t) (-(t*s)) from ct)
    have q := i.right ma
    rw [AtVec,Square.L_mul (s*t),Square.L_mul (-(t*s)),L_neg] at q
    have q₁ := Square.Close.add i q
    rw [L_neg,← neg_add,← add_L,← add_L,Square.L_mul,Square.L_mul] at q₁
    exact q₁.mono (by linarith only)
  rw [Square.L_mul,Square.L_mul]
  exact (((e.L s).trans k).trans j.symm.neg).mono (by linarith only [n])

private theorem layers {α β : ℝ} {A B C D : Rect d k}
    (h : Square.Close α (A+B) (-(C+D))) (r : Square.Close β (A-B) (-(C-D))) :
    Square.Close ((α+β)/2) A (-C) := by
  have q := h.add r
  rw [← neg_add,show A+B+(A-B) = A+A by abel,
    show C+D+(C-D) = C+C by abel,neg_add] at q
  exact doubled q (by linarith only)

private theorem shift_half (ma : Step (80*δ) T T a u) (mb : Step (80*δ) T T b z)
    (ba : Slide T (260000*δ) b a true) (bx : Slide T (4800*δ) b x false) (n : 0 ≤ δ) :
    Square.Close (540000*δ) (L b (L x (T+L a T))) (R z (L x (T-L a T))) := by
  have e : 4800*δ ≤ 4800*δ+2*(80*δ)+260000*δ := by linarith only [n]
  have k := bx.append ba ma
  rw [show (false ^^ true) = true by decide] at k
  exact (Cross.dual_sub mb (bx.mono e) k).mono (by linarith only [n])

private theorem shifted {α β : ℝ} {X Y A B : Rect d k}
    (h : Square.Close α X (-Y))
    (i : Square.Close β (L b X) (R z A)) (j : Square.Close β (L b Y) (R z B)) :
    Square.Close (β+α+β) A (-B) := by
  have q := h.L b
  rw [inner_neg] at q
  have r := ((i.symm.trans q).trans j.neg).R z⁻¹
  have w (X : Rect d k) : R z⁻¹ (-X) = -(R z⁻¹ X) := Matrix.neg_mul _ _
  rw [w,← R_mul,← R_mul,mul_inv_cancel,R_one,R_one] at r
  exact r

private theorem propagate_aux (ma : Step (80*δ) T T a u) (mb : Step (80*δ) T T b z)
    (ba : Slide T (260000*δ) b a true)
    (bx : Slide T (4800*δ) b x false) (by' : Slide T (4800*δ) b y false)
    (h : Square.Close (24500000*δ) (L x (T+L a T)) (-(L y (T+L a T)))) (n : 0 ≤ δ) :
    Square.Close (25600000*δ) (L x (T-L a T)) (-(L y (T-L a T))) := by
  exact (shifted h (shift_half ma mb ba bx n) (shift_half ma mb ba by' n)).mono
    (by linarith only [n])

theorem propagate (ma : Step (80*δ) T T a u) (mb : Step (80*δ) T T b z)
    (ba : Slide T (260000*δ) b a true)
    (bx : Slide T (4800*δ) b x false) (by' : Slide T (4800*δ) b y false)
    (h : Square.Close (24500000*δ) (L x (T+L a T)) (-(L y (T+L a T)))) (n : 0 ≤ δ) :
    AtVec T (25100000*δ) x (-y) := by
  have r := propagate_aux ma mb ba bx by' h n
  rw [add_L,add_L] at h
  rw [sub_L,sub_L] at r
  rw [AtVec,L_neg]
  exact (layers h r).mono (by linarith only [n])

theorem exchange (ma : Step (80*δ) T T a u) (ms : Step (80*δ) T T s v)
    (mb : Step (80*δ) T T b z) (mp : Step (80*δ) T T p w)
    (ca : Slide T (16384*δ) s a false) (ct : Slide T (1000000*δ) s t true)
    (ba : Slide T (260000*δ) b a true) (bs : Slide T (2048*δ) b s false)
    (bp : Slide T (2048*δ) b p false)
    (e : Square.Close (11200000*δ) (L (b*p) (T+L a T)) (L t (T+L a T))) (n : 0 ≤ δ) :
    Slide T (25200000*δ) s p true := by
  have i := opposite_half ma ms ca ct e n
  have bg : Slide T (2048*δ) b (b*p) false := by
    have q := AtVec.left (show AtVec T _ (b*p) (p*b) from bp) b
    rw [← mul_assoc b p b] at q
    exact q
  have q := propagate ma mb ba ((bs.append bg (mb.comp mp)).mono (by linarith only [n]))
    ((bg.append bs ms).mono (by linarith only [n])) i n
  have h := AtVec.right (show AtVec T _ (b*s) (s*b) from bs) mp
  rw [mul_assoc,mul_assoc] at h
  rw [mul_assoc b p s,← prod_neg] at q
  have l := (h.trans q).left b⁻¹
  rw [inv_mul_cancel_left,inv_mul_cancel_left] at l
  exact l.mono (by linarith only [n])

#print axioms opposite_half
#print axioms exchange
end
end MIPStar.Connes.Phase3Wing.Nacre

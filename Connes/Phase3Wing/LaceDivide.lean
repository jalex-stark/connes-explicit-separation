import Connes.Phase3Wing.LacePin

/-! Recover the missing direction at a corner using only the raw
observations and one right-side projection. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Matrix AltPort Square Trit Clip Cross Scene Balance.Micro
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
variable {d k w l n : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q r : Pin w} {X Y : Obs d} {B : M k}
  {F : Scene g} {x : I}

private theorem negative {X Y : Rect d k} {s : U d} {a : ℝ}
    (h : Square.Close a (X+L s X) (Y+L s Y)) : Cross.Fixed (X-Y) a (-s) := by
  have e := h.symm
  rw [Cross.Fixed,L_neg,sub_L,Square.Close]
  rw [Square.Close] at e
  convert e using 2
  abel

private theorem part_add (F : Scene g) (x : I) (U V : Rect d k) :
    F.part x (U+V) = F.part x U + F.part x V := by
  rw [Scene.part,Matrix.add_mul,Matrix.add_mul]
  rfl

theorem divider (u : F.Keeps q 0)
    (b : IsStarProjection B) (e : Copy T B (136800*δ))
    (h : Meet T X (Clip.read Q p) B (12/5*δ))
    (j : Meet T X (Clip.read Q p) (Clip.read Q r) (12/5*δ))
    (t : Meet T Y (Clip.read Q (F.atPin x 0)) B (12/5*δ))
    (z : Meet T Y (Clip.read Q (F.atPin x 0)) (Clip.read Q q) (12/5*δ))
    (c : Slide T (10891840*δ) (F.axis x 0) (g.u p) true) :
    Cross.Fixed (L (g.u r) (F.corner x) + L (g.u r) (L (g.u p) (F.corner x)) -
      L (g.u q) (F.corner x)) (32800000*δ) (-F.axis x 0) := by
  have a := F.restrict x (Lace.combine (observed (g:=g) b h j) (observed (g:=g) b t z) c)
  have k := (residue (F:=F) (x:=x) b e t).L (g.u p)
  have d := (F.on_corner x (u.all x)).symm
  rw [AtVec,L_mul,L_mul] at d
  have m := ((Square.Close.refl (L (g.u q) (F.corner x))).add d).add k
  rw [show L (g.u p) (0 : Rect _ _) = 0 from Matrix.mul_zero _,add_zero] at m
  simp only [part_add,F.part_L] at a
  rw [add_L (g.u r),add_L (g.u q)] at a
  exact (negative (a.trans m)).mono (by linarith only [g.nonneg])

theorem divide (w : Paid F p 2 x l) (v : Paid F q 0 x n)
    (u : F.Keeps q 0) (o : F.Keeps r 1)
    (b : IsStarProjection B) (e : Copy T B (136800*δ))
    (h : Meet T X (Clip.read Q p) B (12/5*δ))
    (j : Meet T X (Clip.read Q p) (Clip.read Q r) (12/5*δ))
    (t : Meet T Y (Clip.read Q (F.atPin x 0)) B (12/5*δ))
    (z : Meet T Y (Clip.read Q (F.atPin x 0)) (Clip.read Q q) (12/5*δ))
    (c : Slide T (10891840*δ) (F.axis x 0) (g.u p) true) :
    Paid F r 1 x (l+n+32900000) := by
  have k := divider u b e h j t z c
  unfold Paid at w v ⊢
  have hx := v 1
  rw [turn _ _ (show (0:J) ≠ 1 by decide)] at hx
  have hz := o.local_eigen x
  have hw := (w 1).through (F.after x p (o.all (adj x 2)))
  rw [turn _ _ (show (2:J) ≠ 1 by decide)] at hw
  have co := F.commute x (show apart 0 1 2 by decide)
  have i := F.after x p (co.right (g.mirrored r))
  rw [AtVec,L_mul _ (g.u r),L_mul _ (g.u r)] at i
  have a := Cross.reverse (Square.Close.add (F.after x r co) i) (F.after x q co)
  rw [← add_L (_*_ : U d),← add_L (_*_ : U d),← sub_L,← sub_L] at a
  have f : Square.Close 0
      (L (g.u q) (F.corner x) + (L (g.u r) (F.corner x) + L (g.u r) (L (g.u p) (F.corner x)) -
        L (g.u q) (F.corner x)))
      (L (g.u r) (F.corner x) + L (g.u r) (L (g.u p) (F.corner x))) := by
    rw [add_comm,sub_add_cancel]
    exact Square.Close.refl _
  have d := Twine.fourth f hx k hz hw a
  rw [← turn _ _ (show (1:J) ≠ 0 by decide)] at d
  rw [← still _ x] at hz
  exact (from_two (show (0:J) ≠ 1 by decide) d hz).mono (by push_cast; linarith only [g.nonneg])

#print axioms divide
end
end MIPStar.Connes.Phase3Wing.Lace

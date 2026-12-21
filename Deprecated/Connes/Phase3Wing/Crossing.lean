import Deprecated.Connes.Phase3Wing.Lever

/-! Use a single isolated mirror to transport a direction from a partial
law to a second test in the relevant sector. No other side of the proof
uses the additional mirror. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k w l n : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q b : Pin w} {S : U d} {F : Scene g} {x : I} {i j m : J}
set_option maxHeartbeats 550000

theorem Joint.restrict {P V W : U d} (h : Joint T δ P V W) (F : Scene g) (x : I) :
    Square.Close (660480*δ)
      (L V (F.corner x + L P (F.corner x)))
      (L W (F.corner x + L P (F.corner x))) := by
  have z := F.restrict x (show Square.Close (660480*δ) _ _ from h)
  simp only [Scene.part,L,Scene.corner,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] at z ⊢
  exact z

theorem local_rate (l n : ℕ) :
    price δ (2*l+n+24) = 2*price δ l + price δ n + 22*262144*δ := by
  unfold price
  push_cast
  ring

open Scene in
theorem skip (h : Tick F p i x l) (t : Tick F q j x n)
    (e : apart i j m) (v : F.Keeps q j) (z : F.Keeps b m)
    (c : Pivot g p q (F.atPin x m) b S) :
    Tick F b m x (2*l+n+24) := by
  have nd := g.nonneg
  unfold Tick at h t ⊢
  have hx := t m
  rw [turn _ _ e.2.1] at hx
  have hy := (h j).through (F.after x p (v.all (adj x i)))
  rw [turn _ _ e.1] at hy
  have co : AtVec T (1318912*δ) (F.axis x m * S) (S * F.axis x m) := c.commute
  have hz := (F.eigen x m).through (F.on_corner x co)
  have fw := h m
  rw [turn _ _ e.2.2] at fw
  have cw : AtVec T (1318912*δ) ((-F.axis x m) * S) (S * (-F.axis x m)) := by
    rw [neg_prod,prod_neg]
    exact co.neg
  have hw := fw.through (F.after x p cw)
  have cu := F.commute x (show apart j m i from ⟨e.2.1,e.2.2.symm,e.1.symm⟩)
  have hg := F.after x p (cu.right (g.mirrored q))
  rw [AtVec,L_mul _ (g.u q),L_mul _ (g.u q)] at hg
  have hb := c.first.restrict F x
  rw [add_L,add_L] at hb
  have u := Twine.fourth hb hx hy hz hw hg
  have a := (Square.Close.refl (F.corner x)).add
    (show Square.Close (9216*δ) _ _ from F.eigen x m)
  have d := (((a.L (g.u b)).symm.trans (c.second.restrict F x)).trans (a.L S))
  rw [add_L,add_L] at d
  have k := u.move (doubled d (b := 339456*δ) (by linarith only [nd]))
  rw [← turn _ _ (Ne.symm e.2.1)] at k
  have y := z.local_eigen x
  rw [← still _ x] at y
  rw [local_rate]
  exact (from_two e.2.1 k y).mono (by linarith only [nd])

#print axioms skip
end
end MIPStar.Connes.Phase3Wing.Balance

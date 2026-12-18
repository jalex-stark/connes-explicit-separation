module

public import Connes.Cross.Transport

@[expose] public section
/-! Directed propagation across half and full parity tests. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a b : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}

/-- Moving along the matching leaves one parity bit unchanged. -/
def adj (x : I) (i : J) : I :=
  code (if i = 0 then split 0 x else opp (split 0 x))
    (if i = 1 then split 1 x else opp (split 1 x))

theorem kept : ∀ x i, split i (adj x i) = split i x := by decide

theorem changed : ∀ x i j, i ≠ j → split j (adj x i) = opp (split j x) := by decide

namespace Scene

variable {F : Scene g} {p q r : Pin w} {x : I} {i j m : J}

theorem still (F : Scene g) (x : I) (i : J) : F.axis (adj x i) i = F.axis x i := by
  rw [axis,axis,atPin,atPin,kept]

theorem turn (F : Scene g) (x : I) (e : i ≠ j) :
    F.axis (adj x i) j = -(F.axis x j) := by
  rw [axis,atPin,changed _ _ _ e]
  exact g.flipped (F.atPin x j)

theorem restrict_branch (F : Scene g) (x : I) (t : g.Branch p q r) :
    Square.Close (2048*δ)
      (L (g.u q) (F.corner x + L (g.u p) (F.corner x)))
      (L (g.u r) (F.corner x + L (g.u p) (F.corner x))) := by
  have h := F.restrict x (show Square.Close (2048*δ) _ _ from t)
  simp only [part,L,corner,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc] at h ⊢
  exact h

theorem Direction.gate (h : F.Direction p x (adj x i) a)
    (t : F.Direction q (adj x i) (adj (adj x i) j) a)
    (e : i ≠ j) (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    F.Direction q x (adj x j) (5*a+26624*δ) := by
  have s := h.by_commute t u c
  rw [turn _ _ (Ne.symm e),still,← turn _ _ (Ne.symm e)] at s
  have z := v.local_eigen x
  rw [← still _ x] at z
  exact (from_two e s z).mono (by have := g.nonneg; linarith)

theorem Direction.full (h : F.Direction p x (adj x i) a)
    (e : apart i j m) (v : F.Keeps q j) (w : F.Keeps r m)
    (c : AtVec T (8192*δ) (g.u r * g.u p) (g.u q)) :
    F.Direction q x (adj x j) (a+47104*δ) := by
  have k := (h m).through (F.after x p (w.all (adj x i)))
  have b := F.on_corner x c
  rw [AtVec,L_mul] at b
  have s := k.move b.symm
  rw [turn _ _ e.2.2,← turn _ _ e.2.1] at s
  have z := v.local_eigen x
  rw [← still _ x] at z
  exact (from_two e.2.1 z s).mono (by have := g.nonneg; linarith)

theorem Direction.side {y : I} (h : F.Direction q x y a)
    (c : g.Branch (F.atPin x i) q r) :
    F.Direction r x y (a+20480*δ) := by
  have z := (Square.Close.refl (F.corner x)).add
    (show Square.Close (9216*δ) _ _ from F.eigen x i)
  have k := (((z.L (g.u q)).symm.trans (F.restrict_branch x c)).trans (z.L (g.u r)))
  rw [add_L,add_L] at k
  have t := doubled k (b := 10240*δ) (by linarith)
  exact fun j => ((h j).move t.symm).mono (by linarith)

theorem Direction.partial (h : F.Direction p x (adj x i) a)
    (t : F.Direction q x (adj x j) a)
    (e : apart i j m) (v : F.Keeps q j) (w : F.Keeps r m)
    (c : g.Branch p q r) :
    F.Direction r x (adj x m) (6*a+112640*δ) := by
  have n := g.nonneg
  have ha := (rectHSNorm_nonneg _ _).trans (h i)
  have hx := t m
  rw [turn _ _ e.2.1] at hx
  have hy := (h j).through (F.after x p (v.all (adj x i)))
  rw [turn _ _ e.1] at hy
  have hz := w.local_eigen x
  have hw := (h m).through (F.after x p (w.all (adj x i)))
  rw [turn _ _ e.2.2] at hw
  have c' := F.commute x (show apart j m i from ⟨e.2.1,e.2.2.symm,e.1.symm⟩)
  have hg := F.after x p (c'.right (g.mirrored q))
  rw [AtVec,L_mul _ (g.u q),L_mul _ (g.u q)] at hg
  have hb := F.restrict_branch x c
  rw [add_L,add_L] at hb
  have u := Fixed.fourth (a := a+11264*δ) hb (hx.mono (by linarith))
    (hy.mono (by linarith)) (hz.mono (by linarith)) (hw.mono (by linarith)) hg
  rw [← turn _ _ (Ne.symm e.2.1)] at u
  rw [← still _ x] at hz
  exact (from_two e.2.1 u hz).mono (by linarith)

end Scene
end
end MIPStar.Connes.Cross

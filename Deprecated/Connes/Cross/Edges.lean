import Connes.Cross.Edges
import Deprecated.Connes.Cross.Transport

/-! Declarations formerly in `Connes.Cross.Edges` that no main theorem uses. -/

/-! Directed propagation across half and full parity tests. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a b : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}

namespace Scene

variable {F : Scene g} {p q r : Pin w} {x : I} {i j m : J}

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

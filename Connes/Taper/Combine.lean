module

public import Connes.Taper.Local

@[expose] public section
/-! Combine complementary compressions at a common side. -/
namespace MIPStar.Connes.Taper

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q : Pin w} {F : Scene g} {x : I} {i j m : J}

set_option maxHeartbeats 800000

theorem switch_axis (e : g.Branch (F.atPin x i) p q) (h : F.Keeps p i)
    (a : apart i j m) :
    Square.Close (32000*δ)
      (L (F.axis x m) (L (g.u p) (F.corner x)))
      (L (F.axis x j) (L (g.u q) (F.corner x))) := by
  have t := F.after x p (F.pair x a.flip)
  rw [AtVec,L_mul] at t
  have y := (local_side e).L (F.axis x j)
  have z := Square.Close.L (h.local_eigen x) (F.axis x j)
  exact ((t.symm.trans z).trans y).mono (by linarith only [g.nonneg])

theorem same_even (e : g.Branch (F.atPin x i) p q) (h : F.Keeps p i)
    (a : apart i j m) :
    Square.Close (115000*δ) (even (g.u p) (F.axis x m) (F.corner x))
      (even (g.u q) (F.axis x j) (F.corner x)) := by
  have t := side_pair e h a
  have ax := Square.Close.trans (F.eigen x m) (Square.Close.symm (F.eigen x j))
  have z := (local_side e).L (F.axis x j)
  have w := (((switch_axis e h a).trans z.symm).L (g.u p)).trans t
  exact (ax.add (w.trans (z.L (g.u q)))).mono (by linarith only [g.nonneg])

theorem same_odd (e : g.Branch (F.atPin x i) p q) (h : F.Keeps p i)
    (a : apart i j m) :
    Square.Close (65000*δ) (odd (g.u p) (F.axis x m) (F.corner x))
      (odd (g.u q) (F.axis x j) (F.corner x)) := by
  have t := (Square.Close.L (F.eigen x m) (g.u p)).trans (local_side e)
  have y := Square.Close.L (F.eigen x j) (g.u q)
  exact ((switch_axis e h a).add (t.trans y.symm)).mono (by linarith only [g.nonneg])

theorem combined (e : g.Branch (F.atPin x i) p q) (h : F.Keeps p i)
    (a : apart i j m) (u : Cap T δ (g.u p) (F.axis x m))
    (v : Cap T δ (-(g.u q)) (F.axis x j)) :
    Tick F p i x 23 := by
  have t := ((same_even e h a).trans ((v.at_corner F x).of_flip)).trans
    (same_odd e h a).symm
  have c := t.symm.trans (u.at_corner F x)
  have l := Twine.eq_opp (show Square.Close _
    (odd (g.u p) (F.axis x m) (F.corner x))
    (-(odd (g.u p) (F.axis x m) (F.corner x))) from c)
  have z := ((Square.Close.L (F.eigen x m) (g.u p)).neg)
  have z' := (l.trans z).neg
  rw [neg_neg,← L_neg] at z'
  have w := h.local_eigen x
  rw [← F.still x i] at w
  rw [← F.turn x a.2.2] at z'
  apply (Scene.from_two a.2.2 w (show Fixed _ _ _ from z')).mono
  unfold price
  norm_num
  linarith only [g.nonneg]

#print axioms combined

end
end MIPStar.Connes.Taper

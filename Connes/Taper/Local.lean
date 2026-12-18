module

public import Connes.Taper.Cap

@[expose] public section
/-! Transport an identification on one selector half over a short
suffix preserving that selector. -/
namespace MIPStar.Connes.Taper

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r : Pin w} {F : Scene g} {x : I} {i : J} {Z : U d} {V : U k}

theorem local_side (e : g.Branch (F.atPin x i) p q) :
    Square.Close (10240*δ) (L (g.u p) (F.corner x)) (L (g.u q) (F.corner x)) := by
  have z := (Square.Close.refl (F.corner x)).add
    (show Square.Close (9216*δ) _ _ from F.eigen x i)
  have k := (((z.L (g.u p)).symm.trans (F.restrict_branch x e)).trans (z.L (g.u q)))
  rw [add_L,add_L] at k
  exact doubled k (by linarith)

theorem part_add (F : Scene g) (x : I) (X Y : Rect d k) :
    F.part x (X+Y) = F.part x X + F.part x Y := by
  rw [Scene.part,Matrix.add_mul,Matrix.add_mul]
  rfl

set_option maxHeartbeats 800000 in
theorem side_move (e : g.Branch (F.atPin x i) p q)
    (a : Step η T T Z V) (c : Slide T (20480*δ) (F.axis x i) Z false) :
    Square.Close (30720*δ+2*η)
      (L (g.u p) (L Z (F.corner x))) (L (g.u q) (L Z (F.corner x))) := by
  have ib := (F.eigen x i).through (F.on_corner x c)
  have z := (Square.Close.refl (L Z (F.corner x))).add
    (show Square.Close _ _ _ from ib)
  have t := (Square.Close.refl (L Z T)).add (Square.Close.L a (F.axis x i))
  have t' := t.trans (Square.Close.add (show Square.Close η _ _ from a)
    (Square.Close.refl (L (F.axis x i) (R V T))))
  rw [LR,← Twine.radd] at t'
  have m := t'.L (g.u p)
  rw [LR] at m
  have r := Square.Close.R (show Square.Close _ _ _ from e) V
  have y := t'.L (g.u q)
  rw [LR] at y
  have s := F.restrict x ((m.trans r).trans y.symm)
  simp only [part_add,Scene.part_L] at s
  have k := (((z.L (g.u p)).symm.trans s).trans (z.L (g.u q)))
  rw [add_L,add_L] at k
  exact doubled k (b := 30720*δ+2*η) (by linarith)

set_option maxHeartbeats 800000 in
theorem side_pair (e : g.Branch (F.atPin x i) p q) (h : F.Keeps p i)
    {j m : J} (a : apart i j m) :
    Square.Close (31040*δ) (L (g.u p) (L (F.axis x j) (L (g.u p) (F.corner x))))
      (L (g.u q) (L (F.axis x j) (L (g.u p) (F.corner x)))) := by
  have c : Slide T (16384*δ) (F.axis x i) (F.axis x j) false := F.commute x a
  have b := c.append (show Slide T (2048*δ) _ _ false from h.all x) (g.mirrored p)
  have u := (g.mirrored (F.atPin x j)).comp (g.mirrored p)
  change Step _ _ _ (F.axis x j * g.u p) _ at u
  have t := side_move e u (b.mono (by linarith only [g.nonneg]))
  rw [L_mul] at t
  exact t.mono (b := 31040*δ) (by linarith)

#print axioms side_pair

end
end MIPStar.Connes.Taper

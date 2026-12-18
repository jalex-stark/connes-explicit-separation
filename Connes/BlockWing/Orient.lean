module

public import Connes.BlockWing.Pair

@[expose] public section
/-! Once the auxiliary signs have been recovered, each complementary
activation can be handled on ordinary registers alone. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w n : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {p q r u : Pin w}
  {F : Scene g} {i j : J}

theorem of_joint (h : g.Branch p q r)
    (a : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    (b : AtVec T (2048*δ) (g.u p * g.u r) (g.u r * g.u p))
    (c : AtVec T (2048*δ) (g.u u * g.u r) (g.u r * g.u u))
    (e : Slide T (8*price δ n) (g.u u) (g.u q) true) :
    Vanishes T (33*price δ n) (g.u p) (g.u u) :=
  Twine.aux h a b c.symm (Twine.switch e) (g.mirrored p) (g.mirrored r)
    (g.mirrored u) (g.involution q) g.nonneg

theorem activate_tick (h : F.Keeps p i)
    (a : Slide T ((33*price δ n)/2) (g.u (F.addr j,0)) (g.u p) true)
    (e : i ≠ j) (x : I) : Tick F p i x (17*n+16) := by
  have u := h.local_eigen x
  rw [← F.still x] at u
  have v : Cross.Fixed (L (g.u p) (F.corner x)) ((33*price δ n)/2+9216*δ)
      (F.axis (adj x i) j) := by
    have z := F.on_corner x ((F.orientation x j (g.u p)).mpr a)
    rw [AtVec,L_mul,L_neg,L_mul] at z
    have w := z.trans (Square.Close.L (F.eigen x j) (g.u p)).neg
    rw [Scene.turn _ _ e,Cross.Fixed,L_neg]
    simpa only [neg_neg] using w.neg
  apply (Scene.from_two e u v).mono
  have c := price_mul (n := n) (t := 17*n+16) (m := 17) g.nonneg (by omega)
  norm_num at c
  linarith only [c,g.nonneg,price_base g.nonneg n]

#print axioms activate_tick
end
end MIPStar.Connes.BlockWing

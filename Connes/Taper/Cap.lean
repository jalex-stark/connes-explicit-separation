module

public import Connes.Twine.Circuit

@[expose] public section
/-! A half-gate with one calibrated tag makes the compression of a
selector to its active branch vanish. We record the even and odd terms
separately so they can be compared across two different gates. -/
namespace MIPStar.Connes.Taper

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section

variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r u : Pin w} {P B : U d}

def even (P B : U d) (X : Rect d k) := L B X + L P (L B (L P X))
def odd (P B : U d) (X : Rect d k) := L B (L P X) + L P (L B X)

def Cap (X : Rect d k) (δ : ℝ) (P B : U d) :=
  Square.Close (20*price δ 0) (even P B X) (-(odd P B X))

set_option maxHeartbeats 900000 in
theorem cap_of_test (h : g.Branch p q r)
    (a : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    (b : AtVec T (2048*δ) (g.u p * g.u r) (g.u r * g.u p))
    (c : AtVec T (2048*δ) (g.u u * g.u r) (g.u r * g.u u))
    (e : Slide T (131072*δ) (g.u u) (g.u q) true) :
    Cap T δ (g.u p) (g.u u) := by
  have m := (Twine.switch e).mono (b := 8*price δ 0)
    (by linarith only [price_base g.nonneg 0,g.nonneg])
  have t := Twine.aux h a b c.symm m (g.mirrored p) (g.mirrored r)
    (g.mirrored u) (g.involution q) g.nonneg
  let P := g.u p
  let B := g.u u
  have s : Square.Close (33*price δ 0) (even P B T + odd P B T)
      (-(even P B T + odd P B T)) := by
    unfold even odd P B
    simp only [add_L] at t
    convert t using 1 <;> abel
  exact (Twine.eq_opp s).mono (by linarith only [price_base g.nonneg 0,g.nonneg])

theorem Cap.sign (h : Cap T δ P (g.u u)) (e : r.1 = u.1) :
    Cap T δ P (g.u r) := by
  rcases (show ∀ a b : K, a = b ∨ a = opp b by decide) r.2 u.2 with v|v
  · rwa [Prod.ext e v]
  · rw [show r = flip u from Prod.ext e v,Registers.flipped]
    simpa only [Cap,even,odd,L_neg,inner_neg,neg_add] using Square.Close.neg h

theorem Cap.at_corner (h : Cap T δ P B) (F : Scene g) (x : I) :
    Cap (F.corner x) δ P B := by
  have e := F.restrict x (show Square.Close _ _ _ from h)
  simp only [Cap,even,odd,Scene.corner,Scene.part,L,Matrix.add_mul,Matrix.neg_mul,
    Matrix.mul_assoc] at e ⊢
  exact e

theorem Cap.of_flip (h : Cap T δ (-P) B) :
    Square.Close (20*price δ 0) (even P B T) (odd P B T) := by
  simpa only [Cap,even,odd,L_neg,inner_neg,neg_add,neg_neg] using h

#print axioms cap_of_test

end
end MIPStar.Connes.Taper

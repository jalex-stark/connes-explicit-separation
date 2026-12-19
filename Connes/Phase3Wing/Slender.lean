import Connes.Phase3Wing.RightArc
import Connes.Taper.Combine

/-! Price the two complementary compressions with the explicit seed
bound. Their sum and difference fix the desired direction. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Matrix AltPort Square Trit Clip Cross Taper Balance
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r u : Pin w} {P B : U d} {F : Scene g} {x : I} {i j m : J}

open Twine (fixed_of_branch compression) in
theorem aux {p q r x : U d} {P R X : U k}
    (c : Square.Close (2048*δ) (L q (T+L p T)) (L r (T+L p T)))
    (u : Slide T (2048*δ) p q false) (v : Slide T (2048*δ) p r false)
    (z : Slide T (2048*δ) r x false) (m : Slide T (35936*δ) q x true)
    (pp : Step (80*δ) T T p P) (rr : Step (80*δ) T T r R)
    (xx : Step (80*δ) T T x X)
    (qq : q*q = 1) :
    Square.Close (170560*δ) (L x (T+L p T)+L p (L x (T+L p T)))
      (-(L x (T+L p T)+L p (L x (T+L p T)))) := by
  have y : Twine.Fixed T (2048*δ) p (q*r) := fixed_of_branch c qq
  have aa := m.prepend z rr
  have ee := u.append v rr
  rw [show (true ^^ false) = true by decide] at aa
  rw [show (false ^^ false) = false by decide] at ee
  have ll := compression y aa ee pp xx
  dsimp only at ll
  exact ll.mono (by linarith only)

def LayerCap (X : Rect d k) (δ : ℝ) (P B : U d) :=
  Square.Close (85280*δ) (even P B X) (-(odd P B X))

set_option maxHeartbeats 900000 in
theorem cap_of_test (h : g.Branch p q r)
    (a : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    (b : AtVec T (2048*δ) (g.u p * g.u r) (g.u r * g.u p))
    (c : AtVec T (2048*δ) (g.u u * g.u r) (g.u r * g.u u))
    (e : Slide T (35936*δ) (g.u u) (g.u q) true) :
    LayerCap T δ (g.u p) (g.u u) := by
  have t := Foil.aux h a b c.symm (Twine.switch e) (g.mirrored p) (g.mirrored r)
    (g.mirrored u) (g.involution q)
  let P := g.u p
  let B := g.u u
  have s : Square.Close (170560*δ) (even P B T + odd P B T)
      (-(even P B T + odd P B T)) := by
    unfold even odd P B
    simp only [add_L] at t
    convert t using 1 <;> abel
  exact (Twine.eq_opp s).mono (by linarith only)

theorem LayerCap.sign (h : LayerCap T δ P (g.u u)) (e : r.1 = u.1) :
    LayerCap T δ P (g.u r) := by
  rcases (show ∀ a b : K, a = b ∨ a = opp b by decide) r.2 u.2 with v|v
  · rwa [Prod.ext e v]
  · rw [show r = flip u from Prod.ext e v,Registers.flipped]
    simpa only [LayerCap,even,odd,L_neg,inner_neg,neg_add] using Square.Close.neg h

theorem LayerCap.at_corner (h : LayerCap T δ P B) (F : Scene g) (x : I) :
    LayerCap (F.corner x) δ P B := by
  have e := F.restrict x (show Square.Close _ _ _ from h)
  simp only [LayerCap,even,odd,Scene.corner,Scene.part,L,Matrix.add_mul,Matrix.neg_mul,
    Matrix.mul_assoc] at e ⊢
  exact e

theorem LayerCap.of_flip (h : LayerCap T δ (-P) B) :
    Square.Close (85280*δ) (even P B T) (odd P B T) := by
  simpa only [LayerCap,even,odd,L_neg,inner_neg,neg_add,neg_neg] using h

theorem combined (e : g.Branch (F.atPin x i) p q) (h : F.Keeps p i)
    (a : apart i j m) (u : LayerCap T δ (g.u p) (F.axis x m))
    (v : LayerCap T δ (-(g.u q)) (F.axis x j)) :
    Micro.Paid F p i x 205000 := by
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
  push_cast
  linarith only [g.nonneg]

#print axioms combined
end
end MIPStar.Connes.Phase3Wing.Foil

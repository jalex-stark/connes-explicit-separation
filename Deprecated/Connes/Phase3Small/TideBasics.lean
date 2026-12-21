import Connes.Phase3Small.TideBasics
import Deprecated.Connes.Phase3Small.CoastCost
import Deprecated.Connes.FocusPair

/-! Declarations formerly in `Connes.Phase3Small.TideBasics` that no main theorem uses. -/

/-! Read the payload comparisons without first weakening them to
bounds on individual cells. In particular the right event can be an
arbitrary set of replies rejected for a fixed left reply. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Matrix Finset Weft
open Win (sign)
open Mux (Meter)
noncomputable section
variable {d k n m : ℕ} {T : Rect d k} {δ : ℝ}
  {w : Mask} {r : w.p.Centers} {s : Relay n m} {o : Weft.Play n m}

variable (D : Coast.Rates (w:=w) r (s.board o) T δ) (h : s.Valid w o)
    (paid : Coast.Paid (w:=w) r s o 600000)
include D h

include paid in
theorem row (x : Fin n) (y : Fin m) (e : y ∈ o.choices x)
    (a : I) (g : Bits) (bad : ∀ j, g j = true → o.check x y a j = false) :
    size ((D.a (s.p.x x)).P a*T*(plain (D.b (s.p.y y))).pick g) ≤ 60000*δ := by
  let f := s.row x y
  let v := D.a (s.p.x x)
  let z := s.p.pass x y
  let B := D.b (s.p.y y)
  have l : size (((D.a z).post f).P (f a)*T*(B.post g).P true) ≤
      (Coast.hitCost (w:=w) r z (s.p.y y) : ℝ)/10*δ := by
    obtain ⟨k,_,q⟩ := h x y e
    apply D.hit _ _ k
    intro i j hi hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true ((bad j hj).symm.trans (q a j i hi t))
  have t := (Coast.agree D h x y e (f a)).rproj ((B.post g).proj true)
  have q : (Coast.extra (w:=w) r s x y : ℝ) + Coast.hitCost (w:=w) r z (s.p.y y) ≤ 600000 := by
    exact_mod_cast paid x y e
  have top : size ((v.post f).P (f a)*T*(B.post g).P true) ≤ 60000*δ :=
    t.bound.trans (by linarith only [l,mul_le_mul_of_nonneg_right q D.nonneg])
  have a₁ := restrict_factor top (v.proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at a₁
  change size (v.P a * v.bunch f (f a) * _ * _) ≤ _ at a₁
  rw [Meter.mul_bunch,if_pos rfl] at a₁
  rw [pick]
  exact a₁

end
end MIPStar.Connes.Phase3Small.Tide

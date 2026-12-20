import Connes.GapFormal.QuadraticMean

/-! Dinur/paper/costdirect.tex. Compose quadratic-mean estimates
without squaring intermediate sums. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Draw
open Real
set_option maxHeartbeats 600000

variable {Z : Type} [Fintype Z] {p : Draw Z} {f g u : Z → ℝ} {x y c : ℝ}

/-- A certificate for the quadratic mean of a scalar term in a stack (sec:direct). -/
def Pays (p : Draw Z) (f : Z → ℝ) (x : ℝ) := p.rms f ≤ x

namespace Pays

/-- The root mean square of a square root pays exactly its root expectation (sec:direct). -/
lemma root (p : Draw Z) (h : ∀ z, 0 ≤ f z) :
    p.Pays (fun z => √(f z)) (√(p.E f)) := (p.rms_root h).le

/-- Enlarge the allowed root mean square cost (sec:direct). -/
lemma cost (h : p.Pays f x) (h' : x ≤ y) : p.Pays f y := le_trans h h'

/-- Add payments using the triangle inequality (sec:direct). -/
lemma add (h : p.Pays f x) (h' : p.Pays g y) :
    p.Pays (fun z => f z+g z) (x+y) := (p.rms_add f g).trans (add_le_add h h')

/-- Scale the payment by a nonnegative factor (sec:direct). -/
lemma scale (h : p.Pays f x) (hc : 0 ≤ c) :
    p.Pays (fun z => c*f z) (c*x) := by
  rw [Pays,p.rms_scale hc]
  exact mul_le_mul_of_nonneg_left h hc

/-- Divide the payment by a positive constant (sec:direct). -/
lemma divide (h : p.Pays f x) (hc : 0 ≤ c) :
    p.Pays (fun z => f z/c) (x/c) := by
  simp only [div_eq_mul_inv,Pays,p.rms_scale' (inv_nonneg.mpr hc)]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hc)

/-- A pointwise root bound passes through a root mean square payment (sec:direct). -/
lemma covers (h : p.Pays f x) (hu : ∀ z, 0 ≤ u z) (he : ∀ z, √(u z) ≤ f z) :
    √(p.E u) ≤ x := (p.lift_root hu he).trans h

/-- Obtain a scaled root payment from a pointwise squared inequality (sec:direct). -/
lemma scaled (p : Draw Z) (hc : 0 ≤ c)
    (hf : ∀ z, 0 ≤ f z) (h : ∀ z, f z ≤ c*g z) :
    p.Pays (fun z => √(f z)) (√c*√(p.E g)) := by
  have e := sqrt_le_sqrt (p.mono h)
  rw [p.scale,sqrt_mul hc] at e
  exact (root p hf).cost e

end Pays
#print axioms Pays.add
#print axioms Pays.covers
#print axioms Pays.scaled
end MIPStar.GapFormal.Signal.Draw

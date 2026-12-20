import Connes.GapFormal.SpectralTest

/-! Dinur/paper/costweighted.tex eq:bothprice. The two real
quadratic completions used in the simultaneous price test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Channel.Fee
open Leakage Hash
set_option maxHeartbeats 1800000

/-- A real binary quadratic form is nonnegative under the minor conditions (eq:bothprice). -/
lemma positive_form {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (d : 0 ≤ a*c-b^2)
    (x y : ℝ) : 0 ≤ a*x^2+2*b*x*y+c*y^2 := by
  rcases ha.eq_or_lt with e|e
  · subst a
    have hb : b = 0 := by nlinarith only [d,sq_nonneg b]
    rw [hb]
    simpa using mul_nonneg hc (sq_nonneg y)
  apply nonneg_of_mul_nonneg_right _ e
  convert add_nonneg (sq_nonneg (a*x+b*y)) (mul_nonneg d (sq_nonneg y)) using 1
  ring

/-- The adjugate of the completed matrix has nonnegative quadratic form (eq:bothprice). -/
lemma H_ok (x y : ℝ) :
    0 ≤ h₃*x^2-2*h₂*x*y+h₁*y^2 := by
  obtain ⟨p,q,v⟩ := hh_ok
  have d : 0 ≤ h₃*h₁-(-h₂)^2 := by
    rw [neg_sq,mul_comm]; exact v.le
  convert positive_form q.le p.le d x y using 1
  ring

/-- Quadratic and linear terms in the two auxiliary coordinates (eq:bothprice). -/
def hform (a b x y : ℝ) :=
  h₁*a^2+2*h₂*a*b+h₃*b^2-2*x*a-2*y*b

/-- Eliminate the two auxiliary coordinates by a Schur complement bound (eq:bothprice). -/
lemma schur (a b x y : ℝ) :
    -(h₃*x^2-2*h₂*x*y+h₁*y^2) ≤ determinant*hform a b x y := by
  rw [← sub_nonneg]
  convert H_ok (h₁*a+h₂*b-x) (h₂*a+h₃*b-y) using 1
  unfold determinant hform
  ring

variable (t i j a b : ℝ)
/-- Collect all auxiliary terms of the scalar test into one quadratic form (eq:bothprice). -/
lemma lifted :
    let x := eigenX t i j
    let y := i-x
    test t i j a b =
      margin t*i^2-2*(1-t)*frac t*i*j-frac t*j^2+rateZ*cap t*j^2 +
      K₀*(t*x)^2+ℓ*(t*i)^2 +
      hform a b ((r+b₀)*y+K₀*m*t*x+ℓ*t*i) ((r+d₀)*y/2+ℓ*t*i) := by
  simp only [test,hform,h₁,h₂,h₃]
  ring

#print axioms positive_form
#print axioms schur
#print axioms lifted
end MIPStar.GapFormal.ScalePrice.Channel.Fee

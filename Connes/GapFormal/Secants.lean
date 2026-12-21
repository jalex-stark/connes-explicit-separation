import Connes.GapFormal.ScalarDual

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace.
After dividing out the positive curvature, the determinant is concave in
the product at fixed sum, as for the undisplaced midpoint. The two prices
use the same three boundary checks. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
set_option maxHeartbeats 2000000

namespace Secant

/-- The three coefficients in the product variable, in descending order. -/
private def a (t k c j : ℝ) :=
  -2*(k*(2*t-1)-t)*(2*(t-k)+(1+c)*j)

private def b (t k c s j : ℝ) :=
  4*(k*s*(t^2-k*(2*t-1))+2*k^2*t-t^2) +
    ((1+c)*(k*(2*t-1)-t^2)*s^2 +
      (2*(c+2)*t^2+k*(1+3*c)-6*k*(1+c)*t)*s +
      2*(4*k*t*(1+c)-k*(1+3*c)-(1+c)*t+2*k^2-2*t^2))*j +
    c/2*((1+c)*(2*t-1)*(2-s)+2-4*k)*j^2

private def d (k c s j : ℝ) :=
  4*k^2*(1-s) + k*((1+c)*(1-s)^2+(4*k+c-1)*(1-s)+2*c)*j +
    c/2*(2*k*(1-s)^2+(2*k+1+c)*(1-s)+(4*k+c-1))*j^2 + c^2/2*(2-s)*j^3

private def det (t k c p q j : ℝ) :=
  a t k c j*(p*q)^2 + b t k c (p+q) j*(p*q) + d k c (p+q) j

private lemma factor (t k c p q j : ℝ) :
    (curvature t p q + j) * det t k c p q j =
      4*diag t k c p q j*diag t k c q p j - p*q*cross t c p q j ^ 2 := by
  unfold det a b d diag cross curvature
  ring

/-- At the low end of the product interval one coordinate is zero or one.
At the high end the coordinates are equal. -/
private theorem edges {t k c : ℝ} (hk : 1 ≤ k) (ht : k ≤ t) (hc : 0 ≤ c)
    (one : ∀ p j, 0 ≤ p → p ≤ 1 → 0 ≤ j → 0 ≤ det t k c p 1 j)
    (same : ∀ p j, 0 ≤ p → p ≤ 1 → 0 ≤ j → 0 ≤ det t k c p p j) :
    Scalar t k c := by
  refine Certificate.scalar ?_ (hk.trans ht) hk hc
  intro p q j hp hu hq hv hj
  refine (mul_nonneg (add_nonneg (curvature_pos (hk.trans ht) hp hq).le hj) ?_).trans_eq
    (factor t k c p q j)
  have hn : 0 ≤ k*(2*t-1)-t := by
    linarith only [hk,ht,mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*t-1 by linarith)]
  have ha : a t k c j ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hn)
      (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht)) (by positivity))
  have h := same ((p+q)/2) j (by positivity) (by linarith) hj
  unfold det at h ⊢
  rw [show (p+q)/2+(p+q)/2=p+q by ring] at h
  have hr : p*q ≤ (p+q)/2*((p+q)/2) := by linarith only [sq_nonneg (p-q)]
  by_cases hs : p+q ≤ 1
  · apply concave_quad ha (mul_nonneg hp.le hq.le) hr _ h
    rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,zero_add,zero_add]
    have : 0 ≤ 1-(p+q) := sub_nonneg.mpr hs
    have : 0 ≤ 2-(p+q) := by linarith
    have : 0 ≤ 4*k+c-1 := by linarith
    have : 0 ≤ k := by linarith
    unfold d
    positivity
  · have e := one (p+q-1) j (by linarith) (by linarith) hj
    unfold det at e
    rw [mul_one, sub_add_cancel] at e
    apply concave_quad ha _ hr e h
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

private def Quad (x y z : ℝ) := 0 < x ∧ y^2 ≤ 4*x*z

private lemma eval {x y z : ℝ} (h : Quad x y z) (p : ℝ) :
    0 ≤ x*p^2 + y*p + z := by
  simpa only [mul_one,one_pow] using quadratic h.1 h.2 p 1

/-- On the diagonal, remove a nonnegative multiple of p(p-m)² from the
linear coefficient in j. The rest is a positive quadratic in p. -/
private theorem price (t k c m : ℝ) (hk : 1 ≤ k) (ht : k ≤ t) (hc : 0 ≤ c)
    (h₀ : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ (k*(2*t-1)-t)*p^2-t*p+k)
    (h₁ : Quad ((1+c)*(t^2-k*(2*t-1)))
      (4*k*t*(1+c)-k*(1+3*c)+(c-1)*t^2-2*t*(1+c)) (2*c*k))
    (h₂ : 0 ≤ (1+c)*(2*t-1)-2*k)
    (h₃ : Quad (2*(4*k*t*(1+c)-2*c*k-c*t-2*t^2-t) + 4*m*(1+c)*(2*t-1)*(t-k))
        (-2*k*(c+2*k+1)-2*m^2*(1+c)*(2*t-1)*(t-k)) (4*k*(c+k)))
    (h₄ : Quad ((1+c)*(2*t-1)) (-(2*k+1)) (c+4*k)) :
    Scalar t k c := by
  have htk := sub_nonneg.mpr ht
  have hkt : 0 ≤ k-1 := sub_nonneg.mpr hk
  have hk' : 0 < k := by linarith
  have ht' : 0 < t := by linarith
  have ht2 : 0 < 2*t-1 := by linarith
  apply edges hk ht hc
  · intro p j hp hu hj
    have h := eval h₁ p
    have h' : 0 ≤ c+4*k-1 := by linarith
    have e : 0 ≤ (1-p)*(4*t^2*(k-1)*p +
        ((1+c)*(t^2-k*(2*t-1))*p^2 +
          (4*k*t*(1+c)-k*(1+3*c)+(c-1)*t^2-2*t*(1+c))*p + 2*c*k)*j +
        c/2*(((1+c)*(2*t-1)-2*k)*p+(c+4*k-1))*j^2 + c^2/2*j^3) := by
      have := sub_nonneg.mpr hu
      positivity
    refine e.trans_eq ?_
    unfold det a b d
    ring
  · intro p j hp hu hj
    have h := h₀ p hp hu
    have l := eval h₃ p
    have r := eval h₄ p
    have e : 0 ≤ (1-p)*(4*((t-k)*p+k)*((k*(2*t-1)-t)*p^2-t*p+k) +
        (2*(1+c)*(2*t-1)*(t-k)*p*(p-m)^2 +
          ((2*(4*k*t*(1+c)-2*c*k-c*t-2*t^2-t) + 4*m*(1+c)*(2*t-1)*(t-k))*p^2 +
            (-2*k*(c+2*k+1)-2*m^2*(1+c)*(2*t-1)*(t-k))*p + 4*k*(c+k)))*j +
        c*((1+c)*(2*t-1)*p^2 + (-(2*k+1))*p + (c+4*k))*j^2 + c^2*j^3) := by
      have := sub_nonneg.mpr hu
      positivity
    refine e.trans_eq ?_
    unfold det a b d
    ring

end Secant
open Secant

/-- First displaced mixed-center price for the last inspection row (eq:ext). -/
theorem priceSecantD : Scalar (188911455/100000000) 1 (57/1000) := by
  apply price _ _ _ (4/5)
  case h₀ =>
    intro p _ hu
    have h : 0 ≤ 1 - (17782291/20000000:ℝ)*p := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hu) h]
  all_goals norm_num [Quad]

/-- Second displaced mixed-center price for the last inspection row (eq:ext). -/
theorem priceSecantE : Scalar (89906087/20000000) (112470653/100000000) (1/4) := by
  apply price _ _ _ (1/2)
  case h₀ =>
    intro p _ _
    rw [sub_eq_add_neg,← neg_mul]
    apply eval
    norm_num [Quad]
  all_goals norm_num [Quad]

end MIPStar.GapFormal.Moving

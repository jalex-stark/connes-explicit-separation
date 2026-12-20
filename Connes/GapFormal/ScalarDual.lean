import Connes.GapFormal.Separation

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace. An equivalent scalar
feasibility test for the slopes used in Beam and Lumen. Dualize the interval
constraint on the displacement before completing the square. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Real
set_option maxHeartbeats 1200000

/-- A positive leading minor and a nonnegative determinant (eq:ext). -/
lemma quadratic {a b d : ℝ} (ha : 0 < a) (h : b^2 ≤ 4*a*d) (x y : ℝ) :
    0 ≤ a*x^2 + b*x*y + d*y^2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*a by positivity)
  linarith only [sq_nonneg (2*a*x+b*y),mul_le_mul_of_nonneg_right h (sq_nonneg y)]

/-- For a translated interval of squared radius D, optimize the positive quadratic with
multiplier j. If D vanishes, take the sole feasible point (eq:ext). -/
theorem interval {a b d D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (h : ∀ j : ℝ, 0 ≤ j → 0 ≤ (a+j)*(d+j*D)+b^2) :
    ∃ x : ℝ, x^2 ≤ D ∧ a*x^2-2*b*x ≤ d := by
  rcases hD.eq_or_lt with hD | hD
  · refine ⟨0,by rw [← hD]; norm_num,?_⟩
    by_contra! hn
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hn
    have t := h (b^2/(-d)) (by have := neg_pos.mpr hn; positivity)
    rw [← hD,mul_zero,add_zero,add_mul,div_neg,neg_mul,div_mul_cancel₀ _ hn.ne] at t
    linarith only [t,mul_neg_of_pos_of_neg ha hn]
  have e : ∃ j : ℝ, 0 ≤ j ∧ b^2 ≤ D*(a+j)^2 ∧ j*(D*(a+j)^2-b^2) = 0 := by
    by_cases he : b^2 ≤ D*a^2
    · exact ⟨0,by simp,by simpa using he,by simp⟩
    have hs := sqrt_pos.mpr hD
    have hj : a ≤ |b|/√D := by
      apply (le_div_iff₀ hs).mpr
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [sq_abs,mul_pow,sq_sqrt hD.le,mul_comm]
      exact le_of_not_ge he
    refine ⟨|b|/√D-a,sub_nonneg.mpr hj,?_⟩
    rw [add_sub_cancel,div_pow,sq_sqrt hD.le,sq_abs,mul_div_cancel₀ _ hD.ne',
      sub_self,mul_zero]
    exact ⟨le_rfl,rfl⟩
  obtain ⟨j,hj,hb,hc⟩ := e
  have ht := add_pos_of_pos_of_nonneg ha hj
  refine ⟨b/(a+j),by rw [div_pow]; exact (div_le_iff₀ (by positivity)).mpr hb,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < (a+j)^2 by positivity)
  have e : (a*(b/(a+j))^2-2*b*(b/(a+j)))*(a+j)^2 =
      a*b^2-2*b^2*(a+j) := by field_simp
  rw [e]
  linarith only [mul_nonneg ht.le (h j hj),hc]

/-- The first constraint is the image price, the second the cost of moving from the midpoint.
Existence suffices on each real and imaginary component (eq:ext). -/
def Scalar (t k c : ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → ∀ u v : ℝ, ∃ C : ℝ,
    2*t*(u-p*C)*(v-q*C)+(1-p*q)*C^2 ≤
      k*((1-q)/p*u^2+(1-p)/q*v^2) ∧
    (C-(u+v)/2)^2 ≤ c*((u^2/p+v^2/q)/2-((u+v)/2)^2)

/-- Quadratic coefficient of the common center before adding the displacement constraint
(eq:ext). -/
def curvature (t p q : ℝ) := 1 + (2*t-1)*p*q

/-- The center coefficient is positive on the spectral domain (eq:ext). -/
lemma curvature_pos {t p q : ℝ} (ht : 1 ≤ t) (hp : 0 < p) (hq : 0 < q) :
    0 < curvature t p q := by
  have : 0 < 2*t-1 := by linarith only [ht]
  unfold curvature
  positivity

/-- First diagonal after multiplying by p (eq:ext). -/
def diag (t k c p q j : ℝ) :=
  (curvature t p q + j)*(k*(1-q)+j/4*(c*(2-p)-p)) + p*(t*q+j/2)^2

/-- Mixed coefficient after eliminating the common center (eq:ext). -/
def cross (t c p q j : ℝ) :=
  (curvature t p q + j)*(-2*t-j*(1+c)/2) + 2*(t*q+j/2)*(t*p+j/2)

/-- Nonnegativity of the scaled two-variable determinant for every dual weight (eq:ext). -/
def Certificate (t k c : ℝ) : Prop :=
  ∀ p q j : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → 0 ≤ j →
    0 ≤ 4*diag t k c p q j*diag t k c q p j - p*q*cross t c p q j ^ 2

/-- The diagonal coefficient is strictly positive on the admissible range (eq:ext). -/
lemma diag_pos {t k c p q j : ℝ}
    (ht : 1 ≤ t) (hk : 1 ≤ k) (hc : 0 ≤ c)
    (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1) (hj : 0 ≤ j) :
    0 < diag t k c p q j := by
  have h₁ := curvature_pos ht hp hq
  have ht' : 0 < t := by linarith only [ht]
  have hk' : 0 < k := by linarith only [hk]
  have z : 0 ≤ k*(1-q) + p*(t*q-curvature t p q/4) := by
    have h : 0 ≤ 4*t-1-(2*t-1)*p := by
      linarith only [ht,mul_le_mul_of_nonneg_left hp' (by linarith : 0 ≤ 2*t-1)]
    unfold curvature
    linarith only [mul_nonneg (show 0 ≤ 4*k-p by linarith) (sub_nonneg.mpr hq'),
      mul_nonneg (mul_pos hp hq).le h]
  have h₂ : 0 < p*(t*q)^2 := by positivity
  have h₃ : 0 ≤ (curvature t p q+j)*j*c*(2-p) := by
    have : 0 ≤ 2-p := by linarith
    positivity
  unfold diag
  linarith only [h₂,h₃,mul_nonneg hj z,
    mul_nonneg (mul_pos h₁ hk').le (sub_nonneg.mpr hq')]

#print axioms interval
#print axioms diag_pos
end MIPStar.GapFormal.Moving

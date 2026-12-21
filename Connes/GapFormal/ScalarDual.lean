import Mathlib

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace. An equivalent scalar
feasibility test for the slopes used in Beam and Lumen. Dualize the interval
constraint on the displacement before completing the square. -/
noncomputable section
namespace MIPStar.GapFormal.Moving

section
open Real
set_option maxHeartbeats 1200000

/-- A positive leading minor and a nonnegative determinant. -/
lemma quadratic {a b d : ℝ} (ha : 0 < a) (h : b^2 ≤ 4*a*d) (x y : ℝ) :
    0 ≤ a*x^2 + b*x*y + d*y^2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*a by positivity)
  linarith only [sq_nonneg (2*a*x+b*y),mul_le_mul_of_nonneg_right h (sq_nonneg y)]

/-- For a translated interval of squared radius D, optimize the positive quadratic with
multiplier j. If D vanishes, take the sole feasible point. -/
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
Existence suffices on each real and imaginary component. -/
def Scalar (t k c : ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → ∀ u v : ℝ, ∃ C : ℝ,
    2*t*(u-p*C)*(v-q*C)+(1-p*q)*C^2 ≤
      k*((1-q)/p*u^2+(1-p)/q*v^2) ∧
    (C-(u+v)/2)^2 ≤ c*((u^2/p+v^2/q)/2-((u+v)/2)^2)

/-- Quadratic coefficient of the common center before adding the displacement constraint. -/
def curvature (t p q : ℝ) := 1 + (2*t-1)*p*q

/-- The center coefficient is positive on the spectral domain. -/
lemma curvature_pos {t p q : ℝ} (ht : 1 ≤ t) (hp : 0 < p) (hq : 0 < q) :
    0 < curvature t p q := by
  have : 0 < 2*t-1 := by linarith only [ht]
  unfold curvature
  positivity

/-- First diagonal after multiplying by p. -/
def diag (t k c p q j : ℝ) :=
  (curvature t p q + j)*(k*(1-q)+j/4*(c*(2-p)-p)) + p*(t*q+j/2)^2

/-- Mixed coefficient after eliminating the common center. -/
def cross (t c p q j : ℝ) :=
  (curvature t p q + j)*(-2*t-j*(1+c)/2) + 2*(t*q+j/2)*(t*p+j/2)

/-- Nonnegativity of the scaled two-variable determinant for every dual weight. -/
def Certificate (t k c : ℝ) : Prop :=
  ∀ p q j : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → 0 ≤ j →
    0 ≤ 4*diag t k c p q j*diag t k c q p j - p*q*cross t c p q j ^ 2

/-- The diagonal coefficient is strictly positive on the admissible range. -/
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

end

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace. The determinant
criterion is uniform over the entire unit square, including the far edges. -/
set_option maxHeartbeats 1800000

variable {t k c p q j : ℝ}

/-- Certify the two-variable quadratic by the determinant test. -/
private lemma det_bound (ht : 1 ≤ t) (hk : 1 ≤ k) (hc : 0 ≤ c)
    (H : Certificate t k c) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hj : 0 ≤ j) (u v : ℝ) :
    0 ≤ diag t k c p q j/p*u^2 + cross t c p q j*u*v + diag t k c q p j/q*v^2 := by
  apply quadratic (div_pos (diag_pos ht hk hc hp hp' hq hq' hj) hp)
  have h := H p q j hp hp' hq hq' hj
  field_simp
  linarith only [h]

/-- Bound the midpoint square by the weighted sum of the squares. -/
private lemma radius (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (u v : ℝ) : 0 ≤ (u^2/p+v^2/q)/2-((u+v)/2)^2 := by
  have h (x a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : x^2 ≤ x^2/a :=
    (le_div_iff₀ ha).mpr (mul_le_of_le_one_right (sq_nonneg _) ha')
  linarith only [h u p hp hp',h v q hq hq',sq_nonneg (u-v)]

/-- Determinant certificates suffice. In particular the choice of center can be made after fixing
both scalars, since no measurement is allowed to depend on it. -/
theorem Certificate.scalar (h : Certificate t k c) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (hc : 0 ≤ c) : Scalar t k c := by
  intro p q hp hp' hq hq' u v
  let m := (u+v)/2
  let A := curvature t p q
  let B := t*(q*u+p*v)
  let e := k*((1-q)/p*u^2+(1-p)/q*v^2)
  let d := e-2*t*u*v+2*B*m-A*m^2
  let D := c*((u^2/p+v^2/q)/2-m^2)
  have hn : 0 ≤ D := mul_nonneg hc (radius hp hp' hq hq' u v)
  have hh (j : ℝ) (hj : 0 ≤ j) : 0 ≤ (A+j)*(d+j*D)+(B-A*m)^2 := by
    refine (det_bound ht hk hc h hp hp' hq hq' hj u v).trans_eq ?_
    unfold d D B e m A diag cross curvature
    field_simp
    ring
  obtain ⟨w,h₁,h₂⟩ := interval (curvature_pos ht hp hq) hn hh
  refine ⟨m+w,?_,?_⟩
  · change _ ≤ e
    unfold d B A curvature at h₂
    linarith only [h₂]
  · change (m+w-m)^2 ≤ D
    rwa [add_sub_cancel_left]

/-- Interpolate between endpoint values of a concave quadratic (sec:moving). -/
lemma concave_quad {a b c l r x : ℝ} (ha : a ≤ 0) (hl : l ≤ x) (hr : x ≤ r)
    (u : 0 ≤ a*l^2+b*l+c) (v : 0 ≤ a*r^2+b*r+c) : 0 ≤ a*x^2+b*x+c := by
  rcases (hl.trans hr).eq_or_lt with he | he
  · rwa [le_antisymm (hr.trans_eq he.symm) hl]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr he)
  linarith only [mul_nonneg (sub_nonneg.mpr hr) u,mul_nonneg (sub_nonneg.mpr hl) v,
    mul_nonneg (mul_nonneg (neg_nonneg.mpr ha) (sub_pos.mpr he).le)
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))]

end MIPStar.GapFormal.Moving

import Connes.GapFormal.ScalarDual

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace. The determinant
criterion is uniform over the entire unit square, including the far edges. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
set_option maxHeartbeats 1800000

variable {t k c p q j : ℝ}

/-- Certify the two-variable quadratic by the determinant test (eq:ext). -/
private lemma det_bound (ht : 1 ≤ t) (hk : 1 ≤ k) (hc : 0 ≤ c)
    (H : Certificate t k c) (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hj : 0 ≤ j) (u v : ℝ) :
    0 ≤ diag t k c p q j/p*u^2 + cross t c p q j*u*v + diag t k c q p j/q*v^2 := by
  apply quadratic (div_pos (diag_pos ht hk hc hp hp' hq hq' hj) hp)
  have h := H p q j hp hp' hq hq' hj
  field_simp
  linarith only [h]

/-- Bound the midpoint square by the weighted sum of the squares (eq:ext). -/
private lemma radius (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (u v : ℝ) : 0 ≤ (u^2/p+v^2/q)/2-((u+v)/2)^2 := by
  have h (x a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : x^2 ≤ x^2/a :=
    (le_div_iff₀ ha).mpr (mul_le_of_le_one_right (sq_nonneg _) ha')
  linarith only [h u p hp hp',h v q hq hq',sq_nonneg (u-v)]

/-- Determinant certificates suffice. In particular the choice of center can be made after fixing
both scalars, since no measurement is allowed to depend on it (eq:ext). -/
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

/-- Nonnegativity of each cubic in the Bernstein representation (eq:ext). -/
def cubic (a b c d j : ℝ) := a + b*j + c*j^2 + d*j^3

/-- Certify the cubic on the positive ray using signs or a quadratic discriminant (eq:ext). -/
lemma cubic_nn (a b c d j : ℝ) (hj : 0 ≤ j)
    (h : 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ d ∧ (0 ≤ b ∨ b^2 ≤ 4*a*c)) :
    0 ≤ cubic a b c d j := by
  obtain ⟨ha,hc,hd,hb⟩ := h
  unfold cubic
  refine add_nonneg ?_ (by positivity)
  rcases hb with h | h
  · positivity
  rcases ha.eq_or_lt with ha | ha
  · rw [← ha,mul_zero,zero_mul] at h
    have he := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))
    rw [he,zero_mul,← ha]
    positivity
  · simpa only [one_pow,mul_one,one_mul] using quadratic ha h 1 j

#print axioms Certificate.scalar
#print axioms cubic_nn
end MIPStar.GapFormal.Moving

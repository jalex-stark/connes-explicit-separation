import Connes.GapFormal.Row

/-! Dinur/paper/costterminal.tex, eq:checkprice. The elementary norm
calculations for combining the two root bounds. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Allocation
open Real
set_option maxHeartbeats 900000

variable {x y a b c d k u v : ℝ}

/-- Cauchy for two independently scaled inputs, including zero inputs (eq:checkprice). -/
lemma scaled_add (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : x^2 ≤ a*c) (g : y^2 ≤ b*d) :
    (x+y)^2 ≤ (a+b)*(c+d) := by
  have s : 2*x*y ≤ b*c+a*d := by
    apply le_of_sq_le_sq _ (by positivity)
    have e := mul_le_mul h g (sq_nonneg y) (mul_nonneg ha hc)
    linarith only [e,sq_nonneg (b*c-a*d)]
  linarith only [h,g,s]

/-- Bound the square of a scaled root at a positive allocation (eq:checkprice). -/
lemma scale_root (k : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    (k*√c)^2 ≤ k^2/a*(a*c) := by
  rw [mul_pow,sq_sqrt hc,← mul_assoc,div_mul_cancel₀ _ ha.ne']

/-- Weighted Cauchy inequality for three root terms (eq:checkprice). -/
lemma three_roots (u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c) :
    (u*√x+v*√y+√c)^2 ≤ (u^2/a+v^2/b+1/k)*(a*x+b*y+k*c) := by
  have e := scaled_add (by positivity) (by positivity) (by positivity) (by positivity)
    (scale_root u ha hx) (scale_root v hb hy)
  simpa only [one_mul,one_pow] using scaled_add
    (by positivity) (by positivity) (by positivity) (by positivity) e (scale_root 1 hk hc)

/-- Weighted Cauchy inequality for two root terms (eq:checkprice). -/
lemma two_roots (u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (u*√x+v*√y)^2 ≤ (u^2/a+v^2/b)*(a*x+b*y) :=
  scaled_add (by positivity) (by positivity) (by positivity) (by positivity)
    (scale_root u ha hx) (scale_root v hb hy)

/-- Cauchy inequality for two sums of root products (eq:checkprice). -/
lemma product_sum (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a*√b+√c*√d ≤ √(a+c)*√(b+d) := by
  apply le_of_sq_le_sq _ (by positivity)
  have h := sq_nonneg (√a*√d-√c*√b)
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hd,sq_sqrt hc,sq_sqrt hb] at h
  rw [add_sq,mul_pow,mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,
    sq_sqrt hd,sq_sqrt (add_nonneg ha hc),sq_sqrt (add_nonneg hb hd)]
  linarith only [h]

/-- A root error with separate measured and variation budgets (eq:checkprice). -/
structure Split (x a b : ℝ) : Prop where
  pos : 0 ≤ x
  left : 0 ≤ a
  right : 0 ≤ b
  le : x ≤ √a+√b

namespace Split

/-- Split a sum of roots into its two squared budgets (eq:checkprice). -/
lemma roots (ha : 0 ≤ a) (hb : 0 ≤ b) : Split (√a+√b) a b :=
  ⟨by positivity,ha,hb,le_rfl⟩

/-- Combine two independent budget splits in Euclidean norm (eq:checkprice). -/
lemma norm (h : Split x a b) (g : Split y c d) : Split (√(x^2+y^2)) (a+c) (b+d) := by
  obtain ⟨hx,ha,hb,h₁⟩ := h
  obtain ⟨hy,hc,hd,h₂⟩ := g
  refine ⟨sqrt_nonneg _,add_nonneg ha hc,add_nonneg hb hd,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),add_sq,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have u := pow_le_pow_left₀ hx h₁ 2
  have v := pow_le_pow_left₀ hy h₂ 2
  rw [add_sq,sq_sqrt ha,sq_sqrt hb] at u
  rw [add_sq,sq_sqrt hc,sq_sqrt hd] at v
  linarith only [u,v,product_sum ha hb hc hd]

/-- Scale the two allowances by the square of the amplitude multiplier (eq:checkprice). -/
lemma scale (h : Split x a b) (hk : 0 ≤ k) : Split (k*x) (k^2*a) (k^2*b) := by
  refine ⟨mul_nonneg hk h.pos,mul_nonneg (sq_nonneg _) h.left,
    mul_nonneg (sq_nonneg _) h.right,?_⟩
  rw [sqrt_mul (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq hk,← mul_add]
  exact mul_le_mul_of_nonneg_left h.le hk

/-- Increasing either budget preserves a valid split (eq:checkprice). -/
lemma increase (h : Split x a b) (hu : a ≤ u) (hv : b ≤ v) : Split x u v :=
  ⟨h.pos,h.left.trans hu,h.right.trans hv,h.le.trans
    (add_le_add (sqrt_le_sqrt hu) (sqrt_le_sqrt hv))⟩

#print axioms norm
#print axioms scale
end Split
#print axioms three_roots
end MIPStar.GapFormal.Signal.Allocation

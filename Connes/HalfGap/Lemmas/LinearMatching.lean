import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.FlagBounds

/-! Dinur/paper/costrest.tex eq:inspect. The accepting comparison at the
inspected positions is a tuple equality. Group by that tuple and the
one fresh answer, preserving the entire linear payment. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {K : Type} [Fintype K]

section
variable {O P : Type} [Fintype O] [Fintype P] [DecidableEq K]
  [DecidableEq A] [DecidableEq B]

/-- Pair an answer table with a real payoff function (eq:inspect). -/
private def applyPay (k : A → B → ℝ) (f : A → B → ℝ) := ∑ a, ∑ b, k a b*f a b

omit [DecidableEq A] [DecidableEq B] in
/-- Interchange the payoff evaluation and a finite sum (eq:inspect). -/
private lemma through {D : Type} [Fintype D] (k : A → B → ℝ) (f : D → A → B → ℝ) :
    applyPay k (fun a b => ∑ d, f d a b) = ∑ d, applyPay k (f d) := by
  simp only [applyPay,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- The payoff of an enabled point mass is its weight times the selected entry (eq:inspect). -/
private lemma atom (k : A → B → ℝ) (p : Prop) [Decidable p] (u : A) (v : B) (h : ℝ) :
    applyPay k (fun a b => if p ∧ u=a ∧ v=b then h else 0) = if p then k u v*h else 0 := by
  by_cases hp : p
  · simp [applyPay,hp,ite_and]
  · simp [applyPay,hp]

omit [Fintype X] [Fintype Y] [DecidableEq ι] [DecidableEq κ] in
/-- Sum over a shared label to select exactly the pairs passing the comparison (eq:inspect). -/
theorem regroup (ψ : ι × κ → ℂ) (E : O → Op ι) (F : P → Op κ)
    (s : O → K) (t : P → K) (f : O → A) (g : P → B) (k : A → B → ℝ) :
    (∑ c, ∑ a, ∑ b, k a b * pair ψ
      (BridgeJoin.group E (fun u => (s u,f u)) (c,a))
      (BridgeJoin.group F (fun v => (t v,g v)) (c,b))) =
    ∑ u, ∑ v, if s u = t v then k (f u) (g v)*pair ψ (E u) (F v) else 0 := by
  let r c a b := pair ψ (BridgeJoin.group E (fun u => (s u,f u)) (c,a))
    (BridgeJoin.group F (fun v => (t v,g v)) (c,b))
  change (∑ c, applyPay k (r c)) = _
  rw [← through]
  simp only [r,BridgeJoin.group_answers,through,atom]
end
variable [Nonempty X] [Nonempty Y] {G : Game X Y A B} {k : X → Y → A → B → ℝ} {t : ℝ}

end MIPStar.GapFormal.ScalePrice
end

/-! Dinur/paper/costexpose.tex, lem:exposed. Scalar weight for the projected
difference after compactifying the resolvent parameter. The endpoint b = 0
gives the separate projected estimate. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Set MeasureTheory Connes.Dinur.BridgeLift
set_option maxHeartbeats 800000
namespace Penalty
variable (c : Penalty)

/-- Primitive of the scalar penalty including the case of zero slope (lem:exposed). -/
private def primitive (s : ℝ) :=
  if c.b = 0 then s^2/(2*c.a)
  else (-c.a * Real.log (c.a-c.b*s) - c.b*s)/c.b^2

/-- Differentiate the primitive on the integration interval (lem:exposed). -/
private lemma deriv (s : ℝ) (hs : s ≤ 1) :
    HasDerivAt c.primitive (c.value s) s := by
  have ha := c.hb.trans_lt c.ha
  unfold primitive value
  by_cases h : c.b = 0
  · simp only [h, if_true, zero_mul, sub_zero]
    convert ((hasDerivAt_id' s).pow 2).div_const (2*c.a) using 1
    norm_num
    field_simp
  · simp only [if_neg h]
    have hb := (hasDerivAt_id' s).const_mul c.b
    have ld := (hb.const_sub c.a).log (c.positive s hs).ne'
    convert (((ld.const_mul (-c.a)).sub hb).div_const (c.b^2)) using 1
    have hn := (c.positive s hs).ne'
    field_simp [hn]
    linear_combination -(mul_inv_cancel₀ hn)
variable {x u : ℝ}

end Penalty
end MIPStar.GapFormal.Image
end

/-! Dinur/paper/costexpose.tex, eq:expbudget. Extract the actual image
component using a dual variable that need not be invertible. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
variable {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

omit [DecidableEq ι] [DecidableEq τ] in
/-- Evaluate the linear and quadratic terms at the chosen multiple of the range inverse
(eq:expbudget). -/
private lemma evaluate {F : Matrix τ ι ℂ} (R : RangeFactor F)
    (H : Matrix τ ι ℂ) (l : ℝ) :
    let T := l • (R.H * H)
    let B := gram (R.P * H)
    Tᴴ * (Fᴴ * H) = l • B ∧ (Fᴴ * H)ᴴ * T = l • B ∧
      Tᴴ * gram F * T = (l*l) • B := by
  dsimp only
  rw [R.gram_range]
  refine ⟨?_,?_,?_⟩
  · rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,← Matrix.mul_assoc,
      ← conjTranspose_mul,← Matrix.mul_assoc F R.H]
    change l • ((R.P * H)ᴴ * H) = _
    rw [conjTranspose_mul,R.starP]
  · rw [Matrix.mul_smul,conjTranspose_mul,conjTranspose_conjTranspose,
      Matrix.mul_assoc,← Matrix.mul_assoc F R.H,← Matrix.mul_assoc]
    rfl
  · rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,conjTranspose_mul,← R.HGram]
    simp only [Matrix.mul_assoc]
variable {K J : Type} {D : K → Op ι} {pos : ∀ t, 0 ≤ D t} {cost : J → Penalty}
  (Q : ImageRule (spectra D pos) cost)

end MIPStar.GapFormal.Image
end

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace. The determinant
criterion is uniform over the entire unit square, including the far edges. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
set_option maxHeartbeats 1800000
variable {t k c p q j : ℝ}

/-- Bound the midpoint square by the weighted sum of the squares (eq:ext). -/
private lemma radius (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (u v : ℝ) : 0 ≤ (u^2/p+v^2/q)/2-((u+v)/2)^2 := by
  have h (x a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : x^2 ≤ x^2/a :=
    (le_div_iff₀ ha).mpr (mul_le_of_le_one_right (sq_nonneg _) ha')
  linarith only [h u p hp hp',h v q hq hq',sq_nonneg (u-v)]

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

end MIPStar.GapFormal.Moving
end

/-! Dinur/paper/costmoving.tex, midpoint rule. At a fixed sum the
determinant is concave in the product, so only three edges remain. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
set_option maxHeartbeats 1400000
variable {t k p q : ℝ}

/-- Diagonal numerator of the midpoint quadratic (sec:moving). -/
private def A (t k p q : ℝ) := 4*k*(1-q)+2*t*p*q*(2-p)-p*(1-p*q)

/-- Off-diagonal numerator for the midpoint test (sec:moving). -/
private def B (t p q : ℝ) := 2*t*(2-p-q+p*q)+1-p*q

/-- The diagonal is positive on the stated domain (sec:moving). -/
private lemma A_pos (ht : 3/2 ≤ t) (hk : 1 ≤ k)
    (hp : 0 < p) (hu : p ≤ 1) (hq : 0 ≤ q) (hv : q ≤ 1) : 0 < A t k p q := by
  have he : 0 < 2*t*(2-p)-(1-p) := by
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ 2-p by linarith),hu]
  have h : 0 < 4*k-p := by linarith
  have e : A t k p q = (1-q)*(4*k-p)+q*(p*(2*t*(2-p)-(1-p))) := by unfold A; ring
  rw [e]
  rcases hq.eq_or_lt with rfl | hq
  · simpa using h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv) h.le)
      (mul_pos hq (mul_pos hp he))

/-- Linear coefficient in the product variable at a fixed sum (sec:moving). -/
private def qb (t k s : ℝ) :=
  s^2*(8*k*t-4*k-4*t^2) + s*(-24*k*t+4*k+16*t^2)+16*k^2+32*k*t-8*k-16*t^2-8*t

/-- Constant coefficient in the product variable at a fixed sum (sec:moving). -/
private def qc (k s : ℝ) := 16*k^2+4*k*s^2+s*(-16*k^2-4*k)

end MIPStar.GapFormal.Moving
end

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace at t = 9/5.
Generated by a script not included here. A Bernstein basis on the closed square
leaves nonnegative cubics in the interval multiplier. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- Unnormalized Bernstein expansion on the unit interval (eq:ext). -/
private def basis (p a0 a1 a2 a3 : ℝ) :=
  p^0*(1-p)^3*a0 +
  p^1*(1-p)^2*a1 +
  p^2*(1-p)^1*a2 +
  p^3*(1-p)^0*a3

/-- Cubic coefficient at position (0, 0) in the symmetric table (eq:ext). -/
private def b00 (j : ℝ) := cubic 40000000 45480000 5667690 187690 j

/-- Cubic coefficient at position (1, 0) in the symmetric table (eq:ext). -/
private def b10 (j : ℝ) := cubic 80000000 82330000 12114225 469225 j

/-- Cubic coefficient at position (1, 1) in the symmetric table (eq:ext). -/
private def b11 (j : ℝ) := cubic 134400000 112376000 27096134 1126140 j

/-- Cubic coefficient at position (2, 0) in the symmetric table (eq:ext). -/
private def b20 (j : ℝ) := cubic 40000000 39590000 8595380 375380 j

/-- Cubic coefficient at position (2, 1) in the symmetric table (eq:ext). -/
private def b21 (j : ℝ) := cubic 54400000 41663600 19934596 844605 j

/-- Cubic coefficient at position (2, 2) in the symmetric table (eq:ext). -/
private def b22 (j : ℝ) := cubic 14400000 25504800 14143058 563070 j

/-- Cubic coefficient at position (3, 0) in the symmetric table (eq:ext). -/
private def b30 (j : ℝ) := cubic 0 2740000 2148845 93845 j

/-- Cubic coefficient at position (3, 1) in the symmetric table (eq:ext). -/
private def b31 (j : ℝ) := cubic 0 4340800 4952687 187690 j

/-- Cubic coefficient at position (3, 2) in the symmetric table (eq:ext). -/
private def b32 (j : ℝ) := cubic 0 8877600 2803842 93845 j

/-- Cubic coefficient at position (3, 3) in the symmetric table (eq:ext). -/
private def b33 (j : ℝ) := cubic 0 0 0 0 j

/-- Bernstein expansion in the second variable for row 0 (eq:ext). -/
private def row0 (q j : ℝ) := basis q
  (b00 j) (b10 j) (b20 j) (b30 j)

/-- Bernstein expansion in the second variable for row 1 (eq:ext). -/
private def row1 (q j : ℝ) := basis q
  (b10 j) (b11 j) (b21 j) (b31 j)

/-- Bernstein expansion in the second variable for row 2 (eq:ext). -/
private def row2 (q j : ℝ) := basis q
  (b20 j) (b21 j) (b22 j) (b32 j)

/-- Bernstein expansion in the second variable for row 3 (eq:ext). -/
private def row3 (q j : ℝ) := basis q
  (b30 j) (b31 j) (b32 j) (b33 j)

/-- Bivariate Bernstein expansion of the scaled polynomial (eq:ext). -/
private def table (p q j : ℝ) := basis p
  (row0 q j) (row1 q j) (row2 q j) (row3 q j)

end MIPStar.GapFormal.Moving
end

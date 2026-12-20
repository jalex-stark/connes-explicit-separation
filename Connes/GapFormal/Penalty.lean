import Connes.GapFormal.Quadrature

/-! Dinur/paper/costexpose.tex, lem:exposed. Scalar weight for the projected
difference after compactifying the resolvent parameter. The endpoint b = 0
gives the separate projected estimate. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Set MeasureTheory Connes.Dinur.BridgeLift
set_option maxHeartbeats 800000

/-- Pay a times the entropy remainder for b times the full displacement plus a multiple of the
part in the image (lem:exposed). -/
structure Penalty where
  a : ℝ
  b : ℝ
  hb : 0 ≤ b
  ha : b < a

namespace Penalty
variable (c : Penalty)

/-- The sharp coefficient of the quadratic term in the dual estimate (lem:exposed). -/
def fee : ℝ :=
  if c.b = 0 then 1/(2*c.a) else
    (c.a * Real.log (c.a/(c.a-c.b)) - c.b) / c.b^2

/-- Scalar penalty on the projected fraction of a resolvent block (lem:exposed). -/
def value (s : ℝ) := s / (c.a - c.b * s)

/-- The penalty denominator stays positive up to fraction one (lem:exposed). -/
lemma positive (s : ℝ) (hs : s ≤ 1) : 0 < c.a - c.b * s :=
  sub_pos.mpr ((mul_le_of_le_one_right c.hb hs).trans_lt c.ha)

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

/-- The endpoint difference is the advertised fee (lem:exposed). -/
private lemma endpoints : c.primitive 1 - c.primitive 0 = c.fee := by
  have ha := c.hb.trans_lt c.ha
  have hk := sub_pos.mpr c.ha
  by_cases h : c.b = 0
  · simp [primitive,fee,h]
  · simp only [primitive,fee,if_neg h,Real.log_div ha.ne' hk.ne',mul_one,mul_zero,sub_zero]
    ring

/-- Resolvent contraction eigenvalue (lem:exposed). -/
def part (p x : ℝ) := p * rat p x

/-- Contribution of one eigenvalue at a quadrature node (lem:exposed). -/
def entry (p x : ℝ) := (x * rat p x)^2 * c.value (part p x)

variable {x u : ℝ}

/-- The compactified resolvent denominator is positive at positive eigenvalues (lem:exposed). -/
lemma denom (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1-u^2)*x + u^2 := by
  by_cases h : u = 0
  · simpa [h] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith [hu.1,hu.2]) hx.le)
    (sq_pos_of_ne_zero h)

/-- The shrinkage fraction is at most one (lem:exposed). -/
lemma part_le {p : ℝ} (hx : 0 ≤ x) (hp : p ∈ Icc (0:ℝ) 1)
    (h : 0 < (1-p)*x+p) : part p x ≤ 1 := by
  rw [part,rat,← div_eq_mul_inv,div_le_one h]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp.2) hx)

/-- The squared change of variable keeps the fraction at most one (lem:exposed). -/
lemma compact_le (hx : 0 < x) (hu : u ∈ Icc (0:ℝ) 1) : part (u^2) x ≤ 1 :=
  part_le hx.le ⟨sq_nonneg _,by nlinarith [hu.1,hu.2]⟩ (denom hx hu)

/-- The transformed price integrand is continuous on the closed unit interval (lem:exposed). -/
lemma continuous (hx : 0 < x) :
    ContinuousOn (fun u => 2*u*c.entry (u^2) x) (Icc (0:ℝ) 1) := by
  have h : ContinuousOn (fun u => rat (u^2) x) (Icc (0:ℝ) 1) := by
    unfold rat
    exact ContinuousOn.inv₀ (by fun_prop) fun _ hu => (denom hx hu).ne'
  have k : ContinuousOn (fun u => part (u^2) x) (Icc (0:ℝ) 1) :=
    ContinuousOn.mul (by fun_prop) h
  exact ContinuousOn.mul (by fun_prop) ((continuousOn_const.mul h).pow 2 |>.mul
    (k.div (continuousOn_const.sub (continuousOn_const.mul k))
      (fun _ hu => (c.positive _ (compact_le hx hu)).ne')))

/-- Differentiate the transformed resolvent term (lem:exposed). -/
private lemma part_deriv (hx : 0 < x) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => part (u^2) x) (2*u*x*(rat (u^2) x)^2) u := by
  have hs := (hasDerivAt_id' u).pow 2
  have hn := (denom hx hu).ne'
  have ht := ((hs.const_sub 1).mul_const x).add hs
  simp only [part,rat,← div_eq_mul_inv]
  convert hs.div ht hn using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

/-- Integral of the image coefficient, including the separate b = 0 case. Use the substitution s
= p / ((1-p)x+p) in its antiderivative form (lem:exposed). -/
theorem integral (hx : 0 < x) :
    (∫ u in (0:ℝ)..1, 2*u*c.entry (u^2) x) = x*c.fee := by
  let F := fun u => x * c.primitive (part (u^2) x)
  have hd (u) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F (2*u*c.entry (u^2) x) u := by
    rw [uIcc_of_le zero_le_one] at hu
    convert ((c.deriv _ (compact_le hx hu)).comp u (part_deriv hx hu)).const_mul x using 1
    unfold entry
    ring
  have hi := (c.continuous hx).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, ← c.endpoints, mul_sub]
  simp only [F,part,rat,one_pow,one_mul,sub_self,zero_mul,zero_add,inv_one,
    zero_pow (by decide : (2:ℕ) ≠ 0)]

/-- The full one-parameter inequality, in the paper's c,λ notation (lem:exposed). -/
def joint (d : ℝ) (hd : 1 < d) : Penalty := ⟨d,1,zero_le_one,hd⟩

/-- The individual image estimate costs half of D (lem:exposed). -/
def projected : Penalty := ⟨1,0,le_rfl,zero_lt_one⟩

/-- The individual image price integrates to one half (lem:exposed). -/
lemma half : projected.fee = 1/2 := by norm_num [fee,projected]

/-- Compute the joint fee as a logarithmic function of its dual parameter (lem:exposed). -/
lemma joint_fee (d : ℝ) (hd : 1 < d) :
    (joint d hd).fee = d*Real.log (d/(d-1))-1 := by simp [fee,joint]

#print axioms integral
#print axioms half
#print axioms joint_fee
end Penalty
end MIPStar.GapFormal.Image

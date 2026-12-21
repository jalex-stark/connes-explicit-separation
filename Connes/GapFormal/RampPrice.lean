import Connes.GapFormal.RampIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Connes.Dinur.CutoffPenalty

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Explicit primitive and
its behavior at the possibly singular left endpoint. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp

section
open Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1200000
open Bill intervalIntegral

section

/-- The integrand of the explicit primitive in eq:scalederivative. -/
def potentialWeight (f : ℝ → ℝ) (x : ℝ) := f x * x^(-1-powerRatio)

/-- The primitive b in eq:scalederivative, evaluated using real powers. -/
def potential (f : ℝ → ℝ) (x : ℝ) :=
  x^powerRatio * ∫ y in (0:ℝ)..x, potentialWeight f y

/-- The derivative specified by the scalar equation of eq:scalederivative.
It has the value zero at the origin for the supported penalties. -/
def potentialSlope (f : ℝ → ℝ) (x : ℝ) := (f x + powerRatio*potential f x)/x

variable {f : ℝ → ℝ} {η x : ℝ}

/-- Near zero the product defining the primitive integrand vanishes.
Truncating the base of the negative power gives continuity in eq:scalederivative. -/
lemma weight_cont (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1) := by
  have a : Continuous (fun x : ℝ => max η x) := by fun_prop
  have b : Continuous (fun x : ℝ => (max η x)^(-1-powerRatio)) :=
    a.rpow_const fun x => Or.inl ((pos.trans_le (le_max_left _ x)).ne')
  refine (c.mul b.continuousOn).congr ?_
  intro u hu
  simp only [Pi.mul_apply]
  by_cases h : η ≤ u
  · simp only [potentialWeight,max_eq_right h]
  · simp only [potentialWeight,zero u ⟨hu.1,(le_of_not_ge h)⟩,zero_mul]

/-- The explicit primitive vanishes on the same initial interval as f in
eq:scalederivative. -/
lemma potential_zero (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (hx : x ∈ Icc (0:ℝ) η) :
    potential f x = 0 := by
  have h : EqOn (potentialWeight f) (fun _ => 0) (uIcc 0 x) := by
    rw [uIcc_of_le hx.1]
    intro y hy
    rw [potentialWeight,zero y ⟨hy.1,hy.2.trans hx.2⟩,zero_mul]
  simp [potential,integral_congr h]

/-- Both factors of the explicit primitive extend continuously through zero
in eq:scalederivative. -/
lemma potential_cont (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1)) :
    ContinuousOn (potential f) (Icc (0:ℝ) 1) := by
  have c : Continuous (fun x : ℝ => x^powerRatio) :=
    Real.continuous_rpow_const (by norm_num [powerRatio,t])
  apply c.continuousOn.mul
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  refine continuousOn_primitive_interval ?_
  rw [uIcc_of_le zero_le_one]
  exact w.integrableOn_Icc

/-- The slope also extends by zero in eq:scalederivative. -/
lemma slope_cont (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    ContinuousOn (potentialSlope f) (Icc (0:ℝ) 1) := by
  have w := potential_cont (weight_cont c pos zero)
  have d : Continuous (fun x : ℝ => max η x) := by fun_prop
  have e := (c.add ((continuousOn_const (c := powerRatio)).mul w)).div d.continuousOn
    (fun x _ => (pos.trans_le (le_max_left _ x)).ne')
  refine e.congr ?_
  intro u hu
  simp only [Pi.div_apply,Pi.add_apply,Pi.mul_apply]
  by_cases h : η ≤ u
  · simp only [potentialSlope,max_eq_right h]
  · have m : u ∈ Icc (0:ℝ) η := ⟨hu.1,le_of_not_ge h⟩
    simp only [potentialSlope,zero u m,potential_zero zero m,mul_zero,add_zero,zero_div]

end

/-! Differentiate and then
integrate the paper's explicit scalar primitive, including both endpoints. -/
variable {f : ℝ → ℝ} {η x : ℝ}

/-- The derivative of the explicit primitive on the open interval in
eq:scalederivative. The negative power cancels before division by x. -/
lemma potential_diff (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1))
    (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (potential f) (potentialSlope f x) x := by
  have l := w.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1)
  have d := integral_hasDerivAt_right
    (ContinuousOn.intervalIntegrable_of_Icc hx.1.le
      (w.mono (Icc_subset_Icc_right hx.2.le)))
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo l x hx)
    (l.continuousAt (isOpen_Ioo.mem_nhds hx))
  have k := Real.hasDerivAt_rpow_const (p := powerRatio) (Or.inl hx.1.ne')
  apply (k.mul d).congr_deriv
  have a : x^powerRatio * x^(-1-powerRatio) = x⁻¹ := by
    rw [← Real.rpow_add hx.1,show powerRatio + (-1-powerRatio) = -1 by ring,
      Real.rpow_neg_one]
  rw [Real.rpow_sub_one hx.1.ne',potentialWeight,mul_left_comm (x^powerRatio) (f x),
    a,potentialSlope,potential]
  have xp := hx.1
  field_simp
  ring

/-- The continuous derivative integrates to the chosen primitive at every
spectral value including the knots in eq:scalederivative. -/
theorem potential_integral (c : ContinuousOn f (Icc (0:ℝ) 1)) (pos : 0 < η)
    (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    potential f x = ∫ y in (0:ℝ)..x, potentialSlope f y := by
  have w := weight_cont c pos zero
  have sub : Icc 0 x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
  have d (u : ℝ) (hu : u ∈ Ioo (0:ℝ) x) :=
    potential_diff w (show u ∈ Ioo (0:ℝ) 1 from ⟨hu.1,hu.2.trans_le hx.2⟩)
  rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 ((potential_cont w).mono sub) d
    (ContinuousOn.intervalIntegrable_of_Icc hx.1 ((slope_cont c pos zero).mono sub)),
    potential_zero zero ⟨le_rfl,pos.le⟩,sub_zero]

/-- The first-order equation in eq:scalederivative holds at zero as well. -/
lemma potential_equation (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) (x : ℝ) :
    f x = x*potentialSlope f x - powerRatio*potential f x := by
  by_cases h : x = 0
  · subst x
    have e : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,pos.le⟩
    rw [zero 0 e,potential_zero zero e,zero_mul,mul_zero,sub_zero]
  · rw [potentialSlope,mul_div_cancel₀ _ h,add_sub_cancel_right]

end

/-! The formula for a
continuous penalty vanishing near zero and the decoder's retained penalty. -/
section
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Connes.Dinur.BridgeLift Bill Penalty Set MeasureTheory
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G Z : ℝ → Op ι}
open Channel.Fee

/-- The scalar hypotheses with the paper's explicit potential imply the two
integrability assertions and the equality in eq:scalederivative. -/
theorem cutoff_terms (m : Path G Z) (z : Regular Z)
    {f : ℝ → ℝ} (c : ContinuousOn f (Icc (0:ℝ) 1))
    {η : ℝ} (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    IntervalIntegrable (softSide m f) MeasureTheory.volume 0 1 ∧
    IntervalIntegrable (hardSide m (potentialSlope f)) MeasureTheory.volume 0 1 ∧
    (∫ u in (0:ℝ)..1, softSide m f u) =
    (∫ u in (0:ℝ)..1, hardSide m (potentialSlope f) u) :=
  scale_terms m z (slope_cont c pos zero) (potential_integral c pos zero)
    (fun x _ => potential_equation pos zero x)

/-- The original trace identity with the explicit primitive of eq:scalederivative. -/
theorem cutoff_identity {G Z : ℝ → Op ι} (m : Path G Z) (z : Regular Z)
    {f : ℝ → ℝ} (c : ContinuousOn f (Icc (0:ℝ) 1))
    {η : ℝ} (pos : 0 < η) (zero : ∀ x ∈ Icc (0:ℝ) η, f x = 0) :
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (fc (m.pos u) f)) =
    (∫ u in (0:ℝ)..1, volumeWeight u * tr (Z u * fc (m.pos u) (potentialSlope f))) :=
  (cutoff_terms m z c pos zero).2.2

/-- All four branches of the retained penalty agree at their adjacent knots
in the application of eq:scalederivative. -/
lemma retained_cont : Continuous (retained ∘ affine) := by
  have h : Continuous retained := by
    unfold retained
    refine Continuous.if_le continuous_const ?_ continuous_id' continuous_const ?_
    · refine Continuous.if_le (by unfold low; fun_prop) ?_ continuous_id' continuous_const ?_
      · refine Continuous.if_le (by unfold Penalty.mid; fun_prop)
          (by unfold high Penalty.mid; fun_prop) continuous_id' continuous_const ?_
        intro x hx
        subst x
        unfold high
        ring
      · intro x hx
        subst x
        rw [if_pos (by norm_num [keep])]
        norm_num [low,Penalty.mid]
    · intro x hx
      subst x
      rw [if_pos (by norm_num [sideFee,z,lam])]
      norm_num [low,sideFee,z,lam]
  exact h.comp (by unfold affine; fun_prop)

/-- One quarter is below the first knot in eq:scalederivative at the final parameters. -/
lemma retained_zero (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/4)) : (retained ∘ affine) x = 0 := by
  rw [Function.comp_apply,retained]
  apply if_pos
  norm_num [affine,β,sideFee,z,lam]
  linarith only [hx.2]

/-- The identity eq:scalederivative for the actual decoder penalty. -/
theorem retained_identity (m : Path G Z) (z : Regular Z) :
    (∫ u in (0:ℝ)..1, volumeWeight u * reward (m.pos u)) =
    (∫ u in (0:ℝ)..1, hardSide m (potentialSlope (retained ∘ affine)) u) :=
  cutoff_identity m z retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero

end

/-! The scalar integrating factor
compares a polynomial lower test with the true potential at one. -/
section
open Set MeasureTheory Filter Bill Penalty Channel.Fee
open scoped Topology
set_option maxHeartbeats 1400000

section
open intervalIntegral

/-- Division by the initial factor gives a continuous polynomial, including at
zero. This is the boundary condition for the scalar use of eq:scalederivative. -/
lemma factor_primitive {p q : ℝ → ℝ} (k : Primitive p q) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ x, p x = x*r x := by
  induction k with
  | nil => exact ⟨fun _ => 0,continuous_const,fun x => (mul_zero x).symm⟩
  | cons n c _ ih =>
    obtain ⟨r,a,b⟩ := ih
    refine ⟨fun x => c*x^n + r x,by fun_prop,fun x => ?_⟩
    simp only [b x,pow_succ]
    ring

/-- The integrating factor is singular by itself. The product in
eq:scalederivative is continuous since 1 − 2/t is positive. -/
lemma normalized_cont {p q : ℝ → ℝ} (k : Primitive p q) :
    ContinuousOn (fun x : ℝ => x^(-powerRatio)*p x) (Icc 0 1) := by
  obtain ⟨r,a,b⟩ := factor_primitive k
  have pos : 0 < -powerRatio + 1 := by norm_num [powerRatio,t]
  have c : Continuous (fun x : ℝ => x^(-powerRatio+1)) :=
    Real.continuous_rpow_const pos.le
  refine (c.mul a).continuousOn.congr ?_
  intro x hx
  simp only [Pi.mul_apply,b x,← mul_assoc,Real.rpow_add_one' hx.1 pos.ne']

/-- A scalar Euler inequality in eq:scalederivative yields the required
comparison at one. Only the derivative of the polynomial needs a lower test. -/
theorem primitive_order {p q f : ℝ → ℝ} (k : Primitive p q)
    (w : ContinuousOn (potentialWeight f) (Icc (0:ℝ) 1))
    (s : ∀ x ∈ Icc (0:ℝ) 1, x*q x - powerRatio*p x ≤ f x) :
    p 1 ≤ potential f 1 := by
  let W := fun x => ∫ y in (0:ℝ)..x, potentialWeight f y
  let V := fun x : ℝ => x^(-powerRatio)*p x
  have a : ContinuousOn W (Icc 0 1) := by
    rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    refine continuousOn_primitive_interval ?_
    rw [uIcc_of_le zero_le_one]
    exact w.integrableOn_Icc
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      ∃ d : ℝ, HasDerivAt (W - V) d x ∧ 0 ≤ d := by
    have l := w.mono (Ioo_subset_Icc_self : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1)
    have d : HasDerivAt W (potentialWeight f x) x := integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc hx.1.le
        (w.mono (Icc_subset_Icc_right hx.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo l x hx)
      (l.continuousAt (isOpen_Ioo.mem_nhds hx))
    have r := Real.hasDerivAt_rpow_const (p := -powerRatio) (Or.inl hx.1.ne')
    refine ⟨_,d.sub (r.mul ((primitive_calculus k).2.2 x)),?_⟩
    have e : x^(-powerRatio) = x^(-1-powerRatio)*x := by
      rw [← Real.rpow_add_one hx.1.ne',show -1-powerRatio+1 = -powerRatio by ring]
    have b := mul_nonneg (sub_nonneg.mpr (s x (Ioo_subset_Icc_self hx)))
      (Real.rpow_nonneg hx.1.le (-1-powerRatio))
    rw [potentialWeight,e,show -powerRatio-1 = -1-powerRatio by ring]
    linarith only [b]
  have m : MonotoneOn (W - V) (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (a.sub (normalized_cont k))
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,_⟩ := hd x hx
      exact d.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,d,b⟩ := hd x hx
      change 0 ≤ deriv (W - V) x
      rwa [d.deriv]
  have r := m (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [W,V,(primitive_calculus k).1,sub_nonneg,potential] using r

end

/-! The rational polynomial
certifies the endpoint gain for the actual retained penalty. -/

/-- The primitive of the desired line for the secant estimate of sec:scaleprice. -/
def pricePrimitive (x : ℝ) := (123/200)*x^2 + (gain - 123/100)*x

/-- The lower affine test for the actual potential slope in sec:scaleprice. -/
def priceSlope (x : ℝ) := gain - (123/100)*(1-x)

/-- Add the two terms of the sec:scaleprice comparison to a certified polynomial. -/
lemma price_add {p q : ℝ → ℝ} (k : Primitive p q) :
    Primitive (pricePrimitive + p) (priceSlope + q) := by
  have h := Primitive.cons 1 (123/200) (Primitive.cons 0 (gain - 123/100) k)
  convert h using 1
  · funext x
    simp only [Pi.add_apply,pricePrimitive]
    ring
  · funext x
    simp only [Pi.add_apply,priceSlope]
    norm_num
    ring

/-- The exact Euler expression of the affine slope is the sec:scaleprice score. -/
lemma price_equation (x : ℝ) :
    x*priceSlope x - powerRatio*pricePrimitive x = Penalty.quadratic x := by
  unfold priceSlope pricePrimitive Penalty.quadratic powerRatio
  ring

/-- Apply the scalar integrating factor in eq:scalederivative to the polynomial
minorant. This bound is on the actual primitive of the four-piece penalty. -/
theorem endpoint_potential :
    pricePrimitive 1 + prim 1 ≤ potential (retained ∘ affine) 1 := by
  have w := weight_cont retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero
  refine primitive_order (price_add scale_certificate.poly) w ?_
  intro x hx
  simp only [Pi.add_apply,Function.comp_apply]
  have k := scale_certificate.compare x hx.1 hx.2
  linarith only [k,price_equation x]

/-- The one-point input to CutoffSlope.penalty in sec:scaleprice.
The polynomial derivative at one is nonnegative. -/
theorem endpoint_gain : gain ≤ potentialSlope (retained ∘ affine) 1 := by
  have a := mul_le_mul_of_nonneg_left endpoint_potential
    (show 0 ≤ powerRatio by norm_num [powerRatio,t])
  have e := potential_equation (by norm_num : (0:ℝ) < 1/4) retained_zero 1
  have c := scale_certificate.compare 1 zero_le_one le_rfl
  have b := scale_certificate.pos 1 zero_le_one le_rfl
  have h := price_equation 1
  rw [priceSlope] at h
  rw [Function.comp_apply] at e
  linarith only [a,b,c,e,h]

/-! Nonnegativity of the
retained slope for the three-piece derivative estimate of sec:scaleprice. -/
open Connes.Dinur

/-- Positivity of the last branch in sec:scaleprice, including the quadratic
deduction. The positive quadratic term alone more than covers the deduction. -/
lemma high_nonneg {y : ℝ} (a : 1-keep ≤ y) (b : y ≤ 1) : 0 ≤ Penalty.high y := by
  have h : 0 ≤ y := by norm_num [keep] at a; linarith only [a]
  have k : (1-keep)^2 ≤ y^2 := pow_le_pow_left₀ (by norm_num [keep]) a 2
  have e : (y-1+keep)^2 ≤ keep^2 :=
    pow_le_pow_left₀ (by linarith only [a]) (by linarith only [b]) 2
  unfold Penalty.high mid baseFee z Penalty.fee mult θ
  unfold keep at k e ⊢
  linarith only [k,e,pow_nonneg h 3]

/-- All four pieces have nonnegative reward in eq:scalederivative. -/
lemma penalty_nonneg {x : ℝ} (a : x ≤ 1) : 0 ≤ (retained ∘ affine) x := by
  have b : affine x ≤ 1 := by unfold affine β; linarith only [a]
  rw [Function.comp_apply,retained]
  split
  · exact le_rfl
  split
  · unfold low baseFee
    positivity
  next h =>
    split
    · have p := le_of_not_ge h
      unfold mid baseFee z
      norm_num
      positivity
    next v => exact high_nonneg (le_of_not_ge v) b

/-- Positivity of the integrating-factor integral in eq:scalederivative. -/
lemma potential_nonneg {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ potential (retained ∘ affine) x := by
  refine mul_nonneg (Real.rpow_nonneg h.1 _) (intervalIntegral.integral_nonneg h.1 ?_)
  intro u hu
  exact mul_nonneg (penalty_nonneg (hu.2.trans h.2)) (Real.rpow_nonneg hu.1 _)

/-- Nonnegativity on the entire interval, including the short part omitted in
the Bernstein checks of CutoffSlope.penalty. -/
lemma slope_nonneg (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) :
    0 ≤ potentialSlope (retained ∘ affine) x := by
  exact div_nonneg (add_nonneg (penalty_nonneg h.2)
    (mul_nonneg (by norm_num [powerRatio,t]) (potential_nonneg h))) h.1

end

/-! The active smooth branches
have the values and derivatives in CutoffSlope.penalty. -/
open Set MeasureTheory Filter Penalty Channel.Fee
open Bill (t z keep gain powerRatio mult θ)
open scoped Topology
set_option maxHeartbeats 1400000

section
open Connes.Dinur.CutoffSlope

/-- Above one half and before the upper knot in sec:scaleprice, the middle
cubic applies and the deduction is zero. -/
lemma middle_value {x : ℝ} (h : x ∈ Ioo (1/2) (1-w)) :
    (retained ∘ affine) x = f x 0 Penalty.fee := by
  have a : 0 < affine x := by unfold affine β; linarith only [h.1]
  have b : 0 < sideFee := by norm_num [sideFee,z,lam]
  have e : affine x ≤ 1-keep := by
    have c := h.2
    unfold w at c
    unfold affine β keep
    linarith only [c]
  rw [Function.comp_apply,retained,if_neg (by linarith only [a,b] : ¬ affine x ≤ -sideFee),
    if_neg a.not_ge,if_pos e]
  unfold mid affine β z baseFee f Y
  ring

/-- Above the knot in sec:scaleprice, the multiplier applies to the entire
excess of the shifted variable. -/
lemma upper_value {x : ℝ} (h : x ∈ Ioo (1-w) 1) :
    (retained ∘ affine) x = f x (rise x) Penalty.fee := by
  have e : 1-keep < affine x := by
    have c := h.1
    unfold w at c
    unfold affine β keep
    linarith only [c]
  have a : 0 < affine x := lt_trans (by norm_num [keep]) e
  have b : 0 < sideFee := by norm_num [sideFee,z,lam]
  rw [Function.comp_apply,retained,if_neg (by linarith only [a,b] : ¬ affine x ≤ -sideFee),
    if_neg a.not_ge,if_neg e.not_ge]
  unfold high mid affine β z keep baseFee f rise Y
  ring

/-- Differentiate the two active polynomials of sec:scaleprice. The shifting
term is either identically zero or has derivative β. -/
lemma active_cubics (x : ℝ) :
    HasDerivAt (fun u => f u 0 Penalty.fee) (df x 0 Penalty.fee) x ∧
    HasDerivAt (fun u => f u (rise u) Penalty.fee) (df x (rise x) Penalty.fee) x := by
  have y : HasDerivAt Y 1.977 x := by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul 1.977).const_add (1-1.977))
  have m := ((((y.fun_pow 2).const_mul 0.274).div_const 2).const_add 0.0181).add
    (((y.fun_pow 3).const_mul 0.726).div_const 3)
  have r : HasDerivAt rise 1.977 x := (y.sub_const 1).add_const 0.122
  constructor
  · apply (m.sub_const (Penalty.fee*(0:ℝ)^2)).congr_deriv
    unfold df
    norm_num
    ring
  · apply (m.sub ((r.fun_pow 2).const_mul Penalty.fee)).congr_deriv
    unfold df
    norm_num
    ring

end

/-! Apply the secant inequality
with all hypotheses proved for the final decoder parameters. -/
open Connes.Dinur Connes.Dinur.CutoffSlope

/-- The first-order equation and its derivative, on either open interval of
sec:scaleprice where the upper envelope of the second derivative is used. -/
lemma active_slope {x h : ℝ} (a : x ∈ Ioo (0:ℝ) 1)
    (e : (retained ∘ affine) x = f x h Penalty.fee)
    (d : HasDerivAt (retained ∘ affine) (df x h Penalty.fee) x) :
    AtPoint (potentialSlope (retained ∘ affine)) x h Penalty.fee := by
  have l : (0:ℝ) < 1/4 := by norm_num
  have r := potential_diff (weight_cont retained_cont.continuousOn l retained_zero) a
  have v := (d.add (r.const_mul powerRatio)).fun_div (hasDerivAt_id' x) a.1.ne'
  have k : powerRatio = 5/37 := by norm_num [powerRatio,t]
  refine ⟨_,_,potential_nonneg (Ioo_subset_Icc_self a),v,?_,?_⟩
  · rw [← e,← k,← potential_equation l retained_zero x]
  · rw [← k]
    simp only [potentialSlope,Pi.add_apply]
    have p := a.1
    field_simp
    ring

/-- Input on the part before the upper knot in sec:scaleprice. -/
lemma middle_active (x : ℝ) (h : x ∈ Ioo (1/2) (1-w)) :
    AtPoint (potentialSlope (retained ∘ affine)) x 0 Penalty.fee := by
  have a : x ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_trans (by norm_num) h.1,h.2.trans (by norm_num [w])⟩
  apply active_slope a (middle_value h)
  apply (active_cubics x).1.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with y hy using middle_value hy

/-- Input on the part after the upper knot in sec:scaleprice. -/
lemma upper_active (x : ℝ) (h : x ∈ Ioo (1-w) 1) :
    AtPoint (potentialSlope (retained ∘ affine)) x (rise x) Penalty.fee := by
  have a : x ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num [w]) h.1,h.2⟩
  apply active_slope a (upper_value h)
  apply (active_cubics x).2.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with y hy using upper_value hy

/-- The comparison of sec:scaleprice uses the actual integrated derivative
and all the rational bounds in CutoffPenalty and CutoffSecant. -/
theorem slope_price {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    gain - (123/100)*(1-x) ≤ potentialSlope (retained ∘ affine) x := by
  have k := CutoffSlope.penalty
    (slope_cont retained_cont.continuousOn (by norm_num : (0:ℝ) < 1/4) retained_zero)
    slope_nonneg endpoint_gain (by norm_num [gain])
    (by norm_num [CutoffSlope.base,Penalty.fee,mult,θ] : CutoffSlope.base ≤ Penalty.fee)
    middle_active upper_active hx
  rwa [show CutoffSlope.price = 123/100 by norm_num [CutoffSlope.price]] at k

end MIPStar.GapFormal.ScalePrice.Grove.Ramp

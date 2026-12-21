import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Connes.GapFormal.ChargeActive

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. Use
s=((1-u)/u)^5 with u in [0,1]. At an eigenvalue y^5 the cutoff is
the clipped 74th power of y u/(1-u). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}

/-- The saturation point of the cutoff at y^5. -/
def knot (y : ℝ) := 1/(1+y)
/-- Clipped power of a spectral coordinate after changing the scale variable. -/
def wave (y u : ℝ) := (y*u/max (1-u) (y*u))^74
/-- Squared scale as a function of the bounded parameter. -/
def radius (u : ℝ) := (1-u)^10/u^10
/-- Volume density in the bounded parameter. -/
def volumeWeight (u : ℝ) := 10*(1-u)^9/u^11
/-- Logarithmic derivative of an unsaturated positive cutoff. -/
def speed (u : ℝ) := 74/(u*(1-u))

/-- The transition point is positive for a nonnegative coordinate. -/
lemma knot_pos (h : 0 ≤ y) : 0 < knot y := by unfold knot; positivity

/-- The transition point lies at most at one. -/
lemma knot_le (h : 0 ≤ y) : knot y ≤ 1 := by
  rw [knot,div_le_iff₀ (by positivity)]
  linarith

/-- A larger coordinate reaches saturation earlier. -/
lemma knot_anti (p : 0 ≤ x) (h : x ≤ y) : knot y ≤ knot x :=
  one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The clipping denominator is positive under the stated conditions. -/
lemma denom (h : 0 < y) (u : ℝ) : 0 < max (1-u) (y*u) := by
  rcases le_or_gt u 0 with l|l
  · exact lt_max_of_lt_left (by linarith)
  exact lt_max_of_lt_right (by positivity)

/-- The clipped power is nonnegative. -/
lemma wave_nn (y u : ℝ) : 0 ≤ wave y u := Even.pow_nonneg (by decide : Even 74) _

/-- The zero coordinate has zero cutoff at all scales. -/
lemma zero_wave (u : ℝ) : wave 0 u = 0 := by simp [wave]
/-- The cutoff vanishes at the initial parameter. -/
lemma wave_zero (y : ℝ) : wave y 0 = 0 := by simp [wave]

/-- Evaluate the cutoff before saturation. -/
lemma unsat (h : 0 ≤ y) (p : u ≤ knot y) :
    wave y u = (y*u/(1-u))^74 := by
  rw [knot,le_div_iff₀ (by positivity)] at p
  rw [wave,max_eq_left (by nlinarith only [p] : y*u ≤ 1-u)]

/-- The cutoff equals one after saturation. -/
lemma sat (h : 0 < y) (p : knot y ≤ u) : wave y u = 1 := by
  have e := denom h u
  rw [knot,div_le_iff₀ (by positivity)] at p
  have g : 1-u ≤ y*u := by nlinarith only [p]
  rw [max_eq_right g] at e
  rw [wave,max_eq_right g,div_self e.ne',one_pow]

/-- The clipped power is at most one. -/
lemma wave_le (h : 0 ≤ y) (p : 0 ≤ u) : wave y u ≤ 1 := by
  rcases h.eq_or_lt with a|a
  · rw [← a,zero_wave]; norm_num
  exact pow_le_one₀ (div_nonneg (by positivity) (denom a u).le)
    ((div_le_one (denom a u)).mpr (le_max_right ..))

/-- The volume density is nonnegative on the integration interval. -/
lemma weight_nn (h : u ∈ Icc (0:ℝ) 1) : 0 ≤ volumeWeight u :=
  div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr h.2) _))
    (pow_nonneg h.1 _)

/-! Endpoint extensions of the weighted cutoff in costscaleprice.tex (sec:scaleprice). -/

/-- The clipped power is continuous including the endpoints. -/
lemma continuous_wave (h : 0 ≤ y) : Continuous (wave y) := by
  rcases h.eq_or_lt with a|a
  · simp only [← a,show wave 0 = fun _ => 0 from funext zero_wave,continuous_const]
  exact Continuous.pow (Continuous.div (by fun_prop) (by fun_prop)
    (fun u => (denom a u).ne')) _

/-- Cancel the powers introduced by the change of scale. -/
private lemma cancel_wave (z w u : ℝ) {m n : ℕ} (p : 0 < n)
    (h : m + n = 74) :
    z/u^m*(y*u/w)^74 = z*y^74*u^n/w^74 := by
  by_cases hu : u = 0
  · simp [hu,zero_pow p.ne']
  rw [div_pow,mul_pow,show u^74 = u^m*u^n by rw [← pow_add,h]]
  rw [div_mul_div_comm,← div_div]; field_simp

/-- The cutoff times the volume density is continuous. -/
lemma continuous_w (h : 0 ≤ y) : Continuous (fun u => volumeWeight u * wave y u) := by
  rcases h.eq_or_lt with a|a
  · simp only [← a,zero_wave,mul_zero,continuous_const]
  unfold volumeWeight wave
  simp_rw [cancel_wave (y := y) (m := 11) (n := 63) _ _ _ (by decide) rfl]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => pow_ne_zero _ (denom a u).ne'

/-- The cutoff times the squared scale is continuous. -/
lemma continuous_r (h : 0 ≤ y) : Continuous (fun u => radius u * wave y u) := by
  rcases h.eq_or_lt with a|a
  · simp only [← a,zero_wave,mul_zero,continuous_const]
  unfold radius wave
  simp_rw [cancel_wave (y := y) (m := 10) (n := 64) _ _ _ (by decide) rfl]
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => pow_ne_zero _ (denom a u).ne'

/-! Right derivatives for eq:scalederivative including all interior knots. -/

/-- Contribution of the hard spectral cutoff. -/
def flag (y u : ℝ) := if knot y ≤ u then (1:ℝ) else 0

/-- The squared scale has derivative equal to minus the volume density. -/
lemma dr (p : 0 < u) : HasDerivAt radius (-volumeWeight u) u := by
  have d := hasDerivAt_id' u
  apply (((d.const_sub 1).fun_pow 10).fun_div (d.fun_pow 10)
    (pow_ne_zero _ p.ne')).congr_deriv
  unfold volumeWeight
  norm_num
  field_simp
  ring

/-- The product of squared scale and speed is a multiple of the volume density. -/
lemma rs (p : 0 < u) (r : u < 1) :
    radius u * speed u = 37/5 * volumeWeight u := by
  have h := sub_pos.mpr r
  unfold radius speed volumeWeight
  field_simp
  norm_num

/-- Differentiate the unsaturated cutoff. -/
lemma du (h : 0 ≤ y) (p : 0 < u) (r : u < 1) (a : u < knot y) :
    HasDerivAt (wave y) (speed u * wave y u) u := by
  rw [unsat h a.le]
  have d := hasDerivAt_id' u
  have q := sub_pos.mpr r
  apply HasDerivAt.congr_of_eventuallyEq
    (f := fun z => (y*z/(1-z))^74) _ (by
      filter_upwards [gt_mem_nhds a] with z hz using unsat h hz.le)
  apply (((d.const_mul y).fun_div (d.const_sub 1) q.ne').fun_pow 74).congr_deriv
  norm_num [speed]
  rw [pow_succ _ 73]
  field_simp
  ring

/-- The saturated branch has zero right derivative. -/
lemma ds (h : 0 < y) (a : knot y ≤ u) :
    HasDerivWithinAt (wave y) 0 (Ioi u) u := by
  apply (hasDerivWithinAt_const u (Ioi u) (1:ℝ)).congr_of_eventuallyEq _ (sat h a)
  filter_upwards [self_mem_nhdsWithin] with z hz using sat h (a.trans (le_of_lt hz))

/-- Express the right derivative using the saturation indicator. -/
lemma dw (h : 0 ≤ y) (p : 0 < u) (r : u < 1) :
    HasDerivWithinAt (wave y) (speed u * (wave y u - flag y u)) (Ioi u) u := by
  unfold flag
  split_ifs with a
  · have l : 0 < y := h.lt_of_ne fun b => by
      simp only [← b,knot,add_zero,div_one] at a
      exact r.not_ge a
    rw [sat l a,sub_self,mul_zero]
    exact ds l a
  rw [sub_zero]
  exact (du h p r (lt_of_not_ge a)).hasDerivWithinAt

/-! A single interval of the integral in Dinur/paper/costramp.tex,
with a constant number of unsaturated factors (sec:ramp). -/
section
open intervalIntegral

/-- Right derivative law for a product with a fixed number of rising factors. -/
def Rate (f : ℝ → ℝ) (n u : ℝ) :=
  HasDerivWithinAt f (n * speed u * f u) (Ioi u) u

/-- An unsaturated factor contributes one unit of speed. -/
lemma rising (h : 0 ≤ y) (p : 0 < u) (q : u < knot y) : Rate (wave y) 1 u := by
  rw [Rate,one_mul]
  exact (du h p (q.trans_le (knot_le h)) q).hasDerivWithinAt

/-- A saturated factor contributes no speed. -/
lemma flat (h : 0 ≤ y) (l : knot y ≤ u) : Rate (wave y) 0 u := by
  rw [Rate,zero_mul,zero_mul]
  rcases h.eq_or_lt with a|a
  · rw [← a,show wave 0 = fun _ => 0 from funext zero_wave]
    exact hasDerivWithinAt_const u (Ioi u) _
  exact ds a l

/-- Rates add under multiplication. -/
lemma Rate.mul {f g : ℝ → ℝ} {a b : ℝ} (h : Rate f a u) (k : Rate g b u) :
    Rate (fun x => f x * g x) (a+b) u := by
  unfold Rate at *
  exact (h.mul k).congr_deriv (by ring)

/-- Integrate the weighted product on an interval with constant rate. -/
lemma section_cost {a b n : ℝ} {f : ℝ → ℝ} (s : 0 ≤ a) (l : a ≤ b) (r : b ≤ 1)
    (hc : Continuous (fun u => volumeWeight u * f u))
    (hr : Continuous (fun u => radius u * f u))
    (d : ∀ u ∈ Ioo a b, Rate f n u) :
    (n*(37/5)-1)*(∫ u in a..b, volumeWeight u * f u) =
      radius b * f b - radius a * f a := by
  rw [← intervalIntegral.integral_const_mul]
  apply integral_eq_sub_of_hasDeriv_right_of_le_real l hr.continuousOn
  · intro u hu
    have p := s.trans_lt hu.1
    have t := hu.2.trans_le r
    have m := d u hu
    unfold Rate at m
    apply ((dr p).hasDerivWithinAt.mul m).congr_deriv
    linear_combination n * f u * rs p t
  exact (continuous_const.mul hc).continuousOn.integrableOn_Icc

/-- Evaluate squared scale at the transition point. -/
lemma at_knot (h : 0 ≤ y) : radius (knot y) = y^10 := by
  unfold radius knot
  rw [← div_pow]
  congr 1
  field_simp
  ring

/-- Evaluate the weighted cutoff at its transition point. -/
lemma value_knot (h : 0 ≤ y) : radius (knot y) * wave y (knot y) = y^10 := by
  rw [at_knot h]
  rcases h.eq_or_lt with a|a
  · simp [← a]
  rw [sat a le_rfl,mul_one]

/-! First and mixed square moments of the clipped power in costramp.tex (sec:ramp). -/

/-- Join two adjacent integrals of a continuous function. -/
lemma join {a b c : ℝ} {f : ℝ → ℝ} (h : Continuous f) :
    (∫ u in a..b, f u) + (∫ u in b..c, f u) = ∫ u in a..c, f u :=
  integral_add_adjacent_intervals (h.intervalIntegrable ..) (h.intervalIntegrable ..)

/-- Evaluate the first moment of a clipped power. -/
lemma first (h : 0 ≤ y) :
    (∫ u in (0:ℝ)..1, volumeWeight u * wave y u) = (37/32)*y^10 := by
  have p := (knot_pos h).le
  have l := knot_le h
  have c := continuous_w h
  have d := continuous_r h
  have a := section_cost le_rfl p l c d fun _ z => rising h z.1 z.2
  have b := section_cost p l le_rfl c d fun _ z => flat h z.1.le
  rw [value_knot h,wave_zero,mul_zero] at a
  rw [value_knot h,show radius 1 = 0 by norm_num [radius],zero_mul] at b
  rw [← join (b := knot y) c]
  linarith

/-- Compute the mixed boundary contribution at the two transition points. -/
lemma knots (p : 0 ≤ y) (h : y ≤ x) :
    radius (knot x) * (wave x (knot x) * wave y (knot x)) = x^10*(y/x)^74 ∧
    radius (knot y) * (wave x (knot y) * wave y (knot y)) = y^10 := by
  have l := knot_anti p h
  have q := p.trans h
  rcases q.eq_or_lt with a|a
  · have : y = 0 := by linarith
    simp [this,← a,zero_wave]
  rw [← mul_assoc,value_knot q,unsat p l,sat a l,one_mul,value_knot p]
  have e : y*knot x/(1-knot x) = y/x := by
    have g : (1:ℝ)+x ≠ 0 := by positivity
    unfold knot
    rw [show 1-1/(1+x)=x/(1+x) by field_simp; ring]
    field_simp
  rw [e]
  exact ⟨rfl,rfl⟩

/-- The mixed weighted integrand is continuous. -/
lemma continuous_pair (p : 0 ≤ x) (q : 0 ≤ y) :
    Continuous (fun u => volumeWeight u * (wave x u * wave y u)) := by
  simp_rw [← mul_assoc]
  exact (continuous_w p).mul (continuous_wave q)

end

/-! costramp.tex. Mixed second moment computed at three intervals (sec:ramp). -/

/-- Mixed second moment of the clipped powers. -/
def mixed (x y : ℝ) := ∫ u in (0:ℝ)..1, volumeWeight u * (wave x u * wave y u)

/-- The mixed moment is symmetric. -/
lemma mixed_comm (x y : ℝ) : mixed x y = mixed y x := by
  unfold mixed
  simp_rw [mul_comm (wave x _) (wave y _)]

/-- Evaluate the mixed moment by splitting at the two transitions. -/
lemma second (p : 0 ≤ y) (h : y ≤ x) :
    mixed x y = 37/32*y^10 - (5/32-5/69)*(x^10*(y/x)^74) := by
  have q := p.trans h
  have a := (knot_pos q).le
  have b := knot_anti p h
  have l := knot_le p
  have c := continuous_pair q p
  have d : Continuous (fun u => radius u * (wave x u * wave y u)) := by
    simp_rw [← mul_assoc]
    exact (continuous_r q).mul (continuous_wave p)
  have i := section_cost le_rfl a (knot_le q) c d fun _ z =>
    (rising q z.1 z.2).mul (rising p z.1 (z.2.trans_le b))
  have j := section_cost a b l c d fun _ z =>
    (flat q z.1.le).mul (rising p (a.trans_lt z.1) z.2)
  have k := section_cost (knot_pos p).le l le_rfl c d fun _ z =>
    (flat q (b.trans z.1.le)).mul (flat p z.1.le)
  obtain ⟨m,n⟩ := knots p h
  rw [m,wave_zero,zero_mul,mul_zero] at i
  rw [m,n] at j
  rw [n,show radius 1 = 0 by norm_num [radius],zero_mul] at k
  rw [mixed,← join (b := knot y) c,← join (a := 0) (b := knot x) c]
  linarith

/-- Evaluate the second moment for equal coordinates. -/
lemma same (p : 0 ≤ y) : mixed y y = 74/69*y^10 := by
  rw [second p le_rfl]
  rcases p.eq_or_lt with a|a
  · simp [← a]
  rw [div_self a.ne']
  ring

/-! costramp.tex, before eq:cubickernel. At t=74/5 compare directly
to t=4 using the mixed second moment and a positive factorization. -/
open Bill

/-- Prove positivity of the polynomial comparing the two power kernels. -/
lemma factor (h : 0 ≤ x) (p : x ≤ 1) :
    0 ≤ 432 - 999*x^5 + 592*x^10 - 25*x^37 := by
  have e : 432 - 999*x^5 + 592*x^10 - 25*x^37 =
      (1-x)^3 * (432 + 1296*x + 2592*x^2 + 4320*x^3 + 6480*x^4 + 8073*x^5 +
        9099*x^6 + 9558*x^7 + 9450*x^8 + 8775*x^9 + 8125*x^10 + 7500*x^11 +
        6900*x^12 + 6325*x^13 + 5775*x^14 + 5250*x^15 + 4750*x^16 + 4275*x^17 +
        3825*x^18 + 3400*x^19 + 3000*x^20 + 2625*x^21 + 2275*x^22 + 1950*x^23 +
        1650*x^24 + 1375*x^25 + 1125*x^26 + 900*x^27 + 700*x^28 + 525*x^29 +
        375*x^30 + 250*x^31 + 150*x^32 + 75*x^33 + 25*x^34) := by ring
  rw [e]
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr p) _) (by positivity)

/-- Squared ramp norm uses this divisor. -/
def scale := t^2/(t-1)

/-- The distance normalization is positive. -/
lemma spos : 0 < scale := by norm_num [scale,t]

/-- Integrated square distance in fifth-root coordinates, normalized. -/
def metric (x y : ℝ) := (mixed x x + mixed y y - 2*mixed x y)/scale

/-- The normalized ramp distance is symmetric. -/
lemma commute (x y : ℝ) : metric x y = metric y x := by
  rw [metric,metric,mixed_comm y x,add_comm]

/-- Bound the normalized distance after clearing the larger coordinate. -/
lemma poly (p : 0 ≤ y) (h : y ≤ x) (q : 0 < x) :
    4*x^10*metric x y ≤ (x^10-y^10)^2 := by
  have a := factor (sq_nonneg (y/x)) (pow_le_one₀ (div_nonneg p q.le)
    ((div_le_one q).mpr h))
  have e : (y/x)^10 * x^10 = y^10 := by field_simp
  unfold metric scale t
  rw [same q.le,same p,second p h]
  rw [← e]
  linear_combination x^20 / 592 * a

/-! Three scalar bounds underlying costramp.tex eq:rampdist. -/

/-- The mixed moment of nonnegative coordinates is nonnegative. -/
lemma mixed_nn (x y : ℝ) : 0 ≤ mixed x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hu =>
    mul_nonneg (weight_nn hu) (mul_nonneg (wave_nn ..) (wave_nn ..))

/-- Bound the ramp distance by the sum of the two unmixed costs. -/
lemma simple (p : 0 ≤ x) (q : 0 ≤ y) : metric x y ≤ (x^10+y^10)/t := by
  rw [metric,div_le_iff₀ spos,same p,same q]
  unfold scale t
  linarith only [mixed_nn x y]

/-- Prove both distance inequalities for ordered coordinates. -/
lemma ordered (p : 0 ≤ y) (h : y ≤ x) :
    metric x y ≤ (x^5-y^5)^2 ∧ 2*(x^10+y^10)*metric x y ≤ (x^10-y^10)^2 := by
  rcases le_or_gt (metric x y) 0 with a|a
  · exact ⟨a.trans (sq_nonneg _),
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) a).trans (sq_nonneg _)⟩
  have l : 0 < x := by
    rcases (p.trans h).eq_or_lt with e|e
    · have b : y = 0 := by linarith
      simp [← e,b,metric,two_mul] at a
    exact e
  have u := poly p h l
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 4*x^10 by positivity)
    have f : (x^5+y^5)^2 ≤ 4*x^10 := by
      have g := pow_le_pow_left₀ p h 5
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ x^5+y^5)
        (show x^5+y^5 ≤ 2*x^5 by linarith) 2]
    exact u.trans (by
      convert mul_le_mul_of_nonneg_right f (sq_nonneg (x^5-y^5)) using 1
      ring)
  exact le_trans (mul_le_mul_of_nonneg_right
    (by linarith [pow_le_pow_left₀ p h 10] : 2*(x^10+y^10) ≤ 4*x^10) a.le) u

/-- Remove the ordering by symmetry in both distance inequalities. -/
theorem bounds (p : 0 ≤ x) (q : 0 ≤ y) :
    metric x y ≤ (x^5-y^5)^2 ∧ 2*(x^10+y^10)*metric x y ≤ (x^10-y^10)^2 := by
  rcases le_total y x with a|a
  · exact ordered q a
  rw [commute,sub_sq_comm (x^5),sub_sq_comm (x^10),add_comm]
  exact ordered p a

end MIPStar.GapFormal.ScalePrice.Grove.Ramp

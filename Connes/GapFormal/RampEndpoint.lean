import Connes.GapFormal.RampEndpointOrder

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The rational polynomial
certifies the endpoint gain for the actual retained penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Bill Penalty Channel.Fee
open scoped Topology
set_option maxHeartbeats 1400000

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

#print axioms endpoint_potential
#print axioms endpoint_gain
end MIPStar.GapFormal.ScalePrice.Grove.Ramp

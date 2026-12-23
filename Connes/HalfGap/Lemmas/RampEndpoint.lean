import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.TraceRates
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Nonnegativity of the
retained slope for the three-piece derivative estimate of sec:scaleprice. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Bill Penalty Channel.Fee
open scoped Topology
set_option maxHeartbeats 1400000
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

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. The active smooth branches
have the values and derivatives in CutoffSlope.penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Penalty Channel.Fee
open Bill (t z keep gain powerRatio mult θ)
open scoped Topology
set_option maxHeartbeats 1400000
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

end MIPStar.GapFormal.ScalePrice.Grove.Ramp
end

/-! Dinur/paper/costscaleprice.tex, eq:scalederivative. Apply the secant inequality
with all hypotheses proved for the final decoder parameters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Set MeasureTheory Filter Penalty Channel.Fee
open Bill (t z keep gain powerRatio mult θ)
open scoped Topology
set_option maxHeartbeats 1400000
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
end

/-! costramp.tex eq:rampdist. Common rule for two pinched matrices. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill
variable {Q : Grid}

/-- Bound distance using the two separate squared eigenvalues (eq:rampdist). -/
lemma separate {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : distance x y ≤ (x^2+y^2)/t := by
  simpa only [tenth p,tenth q] using Ramp.simple (root_pos p) (root_pos q)

end Block
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costscaleprice.tex. The entire joint cost holds for the verifier.
This section treats the static retained-penalty estimate and the cubic source. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel
variable [CharP F 2] (s : Fin 18 ↪ F)

omit [CharP F 2] in
/-- The actual scalar readings satisfy the required collision dichotomy (sec:scaleprice). -/
lemma rare (b : Bundle F) (q : Fintype.card F = 2^18) :
    Prompt.Rare (chart s) (b.geometry s) := by
  intro w
  have l (t : F) (x : Word F) :
      (b.geometry s).scalar (point (chart s) w t) x = evalAt (n:=14) t x := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  intro x y k
  simpa only [l,q,Nat.cast_pow,Nat.cast_ofNat,Grove.h,
    show (2:ℝ)^18 = 262144 by norm_num] using (Wire.collision 14 x y k)

/-- The retained-penalty bound at a single arbitrary matrix contraction (sec:scaleprice). -/
def LocalStatic : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)),
      Ramp.Static (scan (b.geometry s) M) (chargeOp m)
variable [Nonempty X] (g : Source X Y I J F)

end MIPStar.GapFormal.ScalePrice.Codes
end

/-! costreuse.tex eq:returnscalar with costrest.tex parameters.
Use the same truncated gain at the second penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
open Penalty
variable {x y r : ℝ}

/-- The retained deficit price is positive (eq:returnscalar). -/
lemma fee_pos : 0 < Penalty.fee := by norm_num [Penalty.fee,mult,θ]

/-- The unclipped corrected middle branch bounds the gain from below (eq:returnscalar). -/
lemma cash_low (h : x ≤ 1) : Penalty.mid (1-x)-Penalty.fee*deficit x ≤ cash x := by
  rw [cash,clipped,cubic_of_le h]
  gcongr
  exact le_max_left _ _

/-- The corrected clipped gain is nonnegative (eq:returnscalar). -/
lemma cash_pos (h : 0 ≤ x) : 0 ≤ cash x := by
  rcases le_total ScalePrice.Grove.Bill.keep x with g|g
  · simp only [cash,deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact le_max_right _ _
  have a : 1-ScalePrice.Grove.Bill.keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-ScalePrice.Grove.Bill.keep := by norm_num [ScalePrice.Grove.Bill.keep]
  have e : 0 ≤ ScalePrice.Grove.Bill.keep-x := by linarith
  have m : Penalty.mid (1-ScalePrice.Grove.Bill.keep) ≤ Penalty.mid (1-x) := by
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  apply le_trans _ (cash_low (show x ≤ 1 by linarith))
  rw [sub_nonneg,deficit,shortfall,max_eq_left e]
  refine le_trans ?_ ((show Penalty.fee*ScalePrice.Grove.Bill.keep^2 ≤ Penalty.mid (1-ScalePrice.Grove.Bill.keep) by
    norm_num [Penalty.fee,mult,θ,ScalePrice.Grove.Bill.keep,Penalty.mid,baseFee,z]).trans m)
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) fee_pos.le

/-- Lower bound the corrected gain at zero (eq:returnscalar). -/
lemma cash_zero : Penalty.high 1 ≤ cash 0 := by
  have e := cash_low (x := 0) (by norm_num)
  simpa [deficit,shortfall,Penalty.high,max_eq_left (by norm_num [ScalePrice.Grove.Bill.keep] : 0 ≤ ScalePrice.Grove.Bill.keep)] using e

end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costscaleprice.tex. Reduction to sorted scoring and construction of the cubic source. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel
variable [CharP F 2] (s : Fin 18 ↪ F)

/-- Point-decoding estimate at every trace-one insertion (sec:scaleprice). -/
def LocalScore : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), Flow.Scored m
variable [Nonempty X] (g : Source X Y I J F)

end MIPStar.GapFormal.ScalePrice.Codes
end

/-! costdirections.tex. Integer parameters of the asymmetric locator for degree 14. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}
open Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]

/-- Chosen lower bound on half the polynomial relative distance (sec:directions). -/
def ell : ℝ := 4999/10000

/-- Verify the quadratic separation of the two threshold parameters (sec:directions). -/
lemma ellipse : cutoff+cutoff^2 < ell^2 := by norm_num [cutoff,ell]
variable (q : Fintype.card F = 2^18)
include q

end MIPStar.GapFormal.ScalePrice.Plane
end

/-! Invariant recovery. The array space can be the
realification of a complex Hilbert space. The representation law and
the estimates on the two data arrays are stated here as hypotheses of the lemmas. -/
namespace MIPStar.Connes.Dinur.North
open scoped RealInnerProductSpace
open Finset
noncomputable section
set_option maxHeartbeats 2200000
variable {G E H : Type*} [Fintype G] [AddGroup G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The diagonal comparison after normalizing. -/
theorem charge {A B D T x y a b c δ : ℝ}
    (hp : 0 ≤ 1-δ) (hA : 0 ≤ A) 
    (ha : a^2 ≤ A*x^2) (hb : b^2 ≤ B*y^2)
    (hc : c^2 = 1-δ) (hd : A < 2*D) (he : B ≤ D)
    (hm : (1-δ)*A*B ≤ (2*D-A)*(D-B))
    (ht : T ≤ (c*a+b)^2+δ*a^2) :
    T ≤ D*(2*x^2+y^2) := by
  have hf : (2*(c*a*b))^2 ≤ 4*((2*D-A)*(D-B))*x^2*y^2 := by
    have h := mul_le_mul ha hb (sq_nonneg _) (mul_nonneg hA (sq_nonneg x))
    have g := mul_le_mul_of_nonneg_left h hp
    rw [← hc] at g
    linarith only [g,mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg x) (sq_nonneg y)),
      congrArg (fun w : ℝ => w*(A*B*x^2*y^2)) hc]
  have hu : 2*(c*a*b) ≤ (2*D-A)*x^2+(D-B)*y^2 := by
    by_contra hn
    have he' := lt_of_not_ge hn
    have h0 := add_nonneg (mul_nonneg (sub_pos.mpr hd).le (sq_nonneg x))
      (mul_nonneg (sub_nonneg.mpr he) (sq_nonneg y))
    have h1 := mul_self_lt_mul_self h0 he'
    linarith only [h1,hf,sq_nonneg ((2*D-A)*x^2-(D-B)*y^2)]
  have hh : (c*a+b)^2+δ*a^2=a^2+b^2+2*(c*a*b) := by
    linear_combination a^2 * hc
  linarith only [ht,hh,ha,hb,hu]

end
end MIPStar.Connes.Dinur.North

/-! Partial-position power. These are scalar and capacity implications.
The field construction, measurement transfers and independence laws
are in the paper. -/
namespace MIPStar.Connes.Dinur.HalfGap
open Real Finset
noncomputable section
set_option maxHeartbeats 2400000

/-- At the rounded costs, the two directions of the shared-state estimate
are paid together by the divisor. -/
theorem recovery {x y a b c t : ℝ}
    (ha : a^2 ≤ 5453.195*x^2) (hb : b^2 ≤ 3120.52*y^2)
    (hc : c^2 = 1 - 0.38562)
    (ht : t ≤ (c*a+b)^2 + 0.38562*a^2) :
    t ≤ 5218.376*(2*x^2+y^2) := by
  exact North.charge (by norm_num) (by norm_num) ha hb hc
    (by norm_num) (by norm_num) (by norm_num) ht

/-- Two Chebyshev bounds for either endpoint, charged for both players. -/
theorem packing {t u : ℝ}
    (ht : t ≤ 2*(1090670182179/32768) /
       (268435456*(16966324826223844/(16934*268435456)-942907/256)^2))
    (hu : u ≤ 2*(250204469871/32768) /
       (268435456*(6826594914434973/(16934*268435456)-217153/256)^2)) :
    t+u ≤ 0.000102703 := by
  apply le_trans (add_le_add ht hu)
  norm_num

end
end MIPStar.Connes.Dinur.HalfGap

/-! The plane calculation with a submeasurement on either side.
The bounds on the first two changes are separate for the two
marginals. The fresh loss occurs only in the joint mass. -/
namespace MIPStar.Connes.Dinur.HalfGap
open Real
noncomputable section
set_option maxHeartbeats 2200000

/-- In the color estimate d is failure, a is the charge for it,
b is the balance term, c the deduction for successful decodes. -/
theorem color {p s d t a b c g X z : ℝ}
    (hs : s = X-d)
    (lo : (2*t-1/128)*s-t^2*X-b ≤ (1-1/128)*p)
    (hi : p ≤ 0.000102703*X+0.002249*s+1.015863*g)
    (debit : (1-1/128)*1.015863*g ≤ c*s+z)
    (ha : a = 2*t-1/128-(1-1/128)*0.002249-c) :
    (a-t^2-(1-1/128)*0.000102703)*X ≤ a*d+b+z := by
  rw [ha]
  rw [hs] at lo hi debit
  linarith only [lo,hi,debit]

end
end MIPStar.Connes.Dinur.HalfGap

/-! Common center for two squared-distance bounds.
The weights in the disk lemma have already been normalized to one.
Apply the Schur calculation to real and imaginary parts. -/
namespace MIPStar.Connes.Dinur.Gale
open Real
noncomputable section
set_option maxHeartbeats 1000000

theorem quadratic {A B C : ℝ} (h : 0 < A-2*B+C) (hd : B^2 ≤ A*C)
    (x y : ℝ) : 0 ≤ A*x^2+2*B*x*y+C*y^2 := by
  apply le_of_mul_le_mul_left _ h
  linarith only [sq_nonneg ((A-B)*x+(B-C)*y),
    mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (x+y))]

/-- Use coefficients before the common denominator is cleared. -/
theorem pencil {a b c e f d : ℝ} (hd : 0 < d) (hv : 0 < a-2*b+c)
    (ht : 0 ≤ d*(a*c-b^2)+a*f^2+c*e^2-2*b*e*f)
    (x y : ℝ) :
    ∃ z : ℝ, 0 ≤ a*x^2+2*b*x*y+c*y^2+2*(e*x+f*y)*z-d*z^2 := by
  have h1 : 0 < (d*a+e^2)-2*(d*b+e*f)+(d*c+f^2) := by
    linarith only [mul_pos hd hv,sq_nonneg (e-f)]
  have h2 : (d*b+e*f)^2 ≤ (d*a+e^2)*(d*c+f^2) := by
    linarith only [mul_nonneg hd.le ht]
  refine ⟨(e*x+f*y)/d,?_⟩
  have H := quadratic h1 h2 x y
  field_simp
  linarith only [H]

end
end MIPStar.Connes.Dinur.Gale

/-! costcairn.tex and costreuse.tex. Higher insertion weight for long raw reports. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator

/-- Higher insertion multiplier used with raw line reports (sec:cairn). -/
def big : ℝ := 165/100

/-- Adjusted energy coefficient for the raw comparison (sec:cairn). -/
def billCE := big/(2*θ)+(1-z)*lam/4

/-- Coefficient of the raw retained deficit (sec:cairn). -/
def billFee := big/(2*θ)

/-- Upper branch of the gain with the raw deficit price (sec:cairn). -/
def billHigh (y : ℝ) := Penalty.mid y-billFee*(y-1+ScalePrice.Grove.Bill.keep)^2
variable [Nonempty F] (S : Scan F ι)
variable (P T Y : Op ι)

/-- The return functional, scaled by θ (sec:cairn). -/
def billPotential := θ*spectral clipped T - cost P T/2 -
  θ*billCE*energy S T - big/2*correction S T

/-- Perturb the raw potential by a trace term (sec:cairn). -/
def billObjective (η : ℝ) (X : Op ι) := billPotential S P X + η*tr X

/-- The perturbed raw objective is continuous on the feasible set (sec:cairn). -/
lemma billCont_objective (η : ℝ) : ContinuousOn (billObjective S P η) (domain ι) := by
  have c : ContinuousOn (spectral clipped (ι := ι)) (domain ι) :=
    spectral_cont (G := id) clipped_cont continuousOn_id (fun X e => e.1)
  exact ((((continuousOn_const.mul c).sub ((cont_cost P).continuousOn.div_const _)).sub
    (continuousOn_const.mul (cont_energy S).continuousOn)).sub
    (continuousOn_const.mul (cont_correction S))).add
    (continuousOn_const.mul cont_trace.continuousOn)

/-- Choose a maximizer of the perturbed raw objective (sec:cairn). -/
theorem billExists_max (η : ℝ) :
    ∃ T ∈ domain ι, IsMaxOn (billObjective S P η) (domain ι) T :=
  domain_compact.exists_isMaxOn ⟨0,domain_zero⟩ (billCont_objective S P η)

/-- Quadratic error coefficient for a raw insertion (sec:cairn). -/
def billRemainderCost := θ*radius ι*sqF Y + tr (P*(Y*Y))/2 + θ*billCE*energy S Y + big/2*sqF Y

/-- First order lower estimate for the raw insertion (sec:cairn). -/
def billRate {T : Op ι} (a : 0 ≤ T) (Y : Op ι) :=
  tr (P*(Flow.slack T*Y)) - θ*tr (fc a demand*Y) - 2*θ*billCE*energyPair S T Y + big*saved S a Y

/-- Control the perturbed raw potential by the linear rate and quadratic remainder (sec:cairn). -/
theorem billPotential_shift (p : 0 ≤ P) (a : T ∈ domain ι) (b : 0 ≤ Y)
    (s : ℝ) (d : T+s • Y ∈ domain ι) :
    billPotential S P T + s*billRate S P a.1 Y - s^2*billRemainderCost S P Y ≤
    billPotential S P (T+s • Y) := by
  have h := mul_le_mul_of_nonneg_left (reward_shift T Y s a d) θ_pos.le
  have e := mul_le_mul_of_nonneg_left (correction_shift S a.1 Y s d.1)
    (by norm_num [big] : 0 ≤ big/2)
  unfold billPotential billRate billRemainderCost
  rw [cost_shift P T Y s p a.1 b,energy_shift]
  linarith only [h,e]

/-- One-sided joint estimate needed from the whole and separate tests (sec:cairn). -/
def billSufficient (P : Op ι) : Prop :=
  ∀ {T B : Op ι} {V : Action F ι} (a : 0 ≤ T), Choice S T B V → 0 < payoff S T B V →
    θ*tr ((1-T)*(B*B)) ≤ tr (P*(Flow.slack T*(B*B))) -
      big*energyPair S T (B*B) + big*saved S a (B*B)

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

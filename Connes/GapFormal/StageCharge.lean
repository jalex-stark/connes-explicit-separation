import Connes.GapFormal.FrameCost
import Connes.GapFormal.QuadraticMean

/-! Dinur/paper/costdirect.tex eq:Efull. Charge the two changes
of state and apply the uniform-stage coefficient. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Real
set_option maxHeartbeats 1000000

namespace W
/-- Combined cost of one prefix change including packing and root errors (eq:Efull). -/
def stageFee (T : ℝ) := √T+packed*√T+√(1256/1000*rootError)

/-- The packed displacement price is nonnegative (eq:Efull). -/
lemma packed_nn : 0 ≤ packed := by unfold packed off; positivity
/-- The stage coefficient is nonnegative (eq:Efull). -/
lemma stageFee_nn (T : ℝ) : 0 ≤ stageFee T := by
  have := packed_nn
  unfold stageFee
  positivity

/-- Fixed previous challenges, averaging over the unrevealed data (eq:Efull). -/
theorem stage_cost {T x y b a c η : ℝ} (ht : 0 ≤ T)
    (h₁ : √b ≤ √c+√(T*x)) (h₂ : √c ≤ √rootError*√a+packed*√η)
    (h₃ : √a ≤ √y+√(1256/1000*x)) (h₄ : η ≤ T*x) :
    √b ≤ stageFee T*√x+√rootError*√y := by
  have e := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₄) packed_nn))
  have hh := h₁.trans (add_le_add_left e _)
  rw [sqrt_mul ht,sqrt_mul (by norm_num : (0:ℝ) ≤ 1256/1000)] at hh
  rw [stageFee,sqrt_mul (by norm_num : (0:ℝ) ≤ 1256/1000)]
  linarith only [hh]
end W

variable {Z : Type} [Fintype Z] (μ : Draw Z) {x y b : Z → ℝ} {c d : ℝ}

/-- Lift a two-price root estimate to the averaged losses (eq:Efull). -/
theorem two_prices (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (h : ∀ z, √(b z) ≤ c*√(x z)+d*√(y z)) :
    √(μ.E b) ≤ c*√(μ.E x)+d*√(μ.E y) := by
  have e := μ.lift_add (f:=b) (u:=fun z => c^2*x z) (v:=fun z => d^2*y z)
    (by simpa only [sqrt_mul (sq_nonneg _),sqrt_sq hc,sqrt_sq hd] using h)
    (fun z => mul_nonneg (sq_nonneg _) (hx z)) (fun z => mul_nonneg (sq_nonneg _) (hy z))
  rwa [μ.scale,μ.scale,sqrt_mul (sq_nonneg _),sqrt_mul (sq_nonneg _),sqrt_sq hc,sqrt_sq hd] at e

/-- The law includes stage, type, orientation and the visible prefix. Different stages need only
have the same full marginal (eq:Efull). -/
theorem Tuning.stage_mean {t : Tariff} {f : Fees t} (g : Tuning f)
    {R : ℝ} (hr : 0 ≤ R)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z) (hi : μ.E y ≤ R^2)
    (h : ∀ z, √(b z) ≤ W.stageFee f.TK*√(x z)+√W.rootError*√(y z)) :
    √(18*μ.E b) ≤ √(t.TC*μ.E x)+W.feedback*R := by
  have e := two_prices μ (W.stageFee_nn _) (sqrt_nonneg _) hx hy h
  have eh := sqrt_le_sqrt hi
  rw [sqrt_sq hr] at eh
  have ht := (f.short.funds.pos.trans f.short.funds.cost).le
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 18)]
  refine le_trans ?_ (g.corrections hr)
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [sqrt_mul ht,sqrt_mul (by norm_num [W.rootError] : 0 ≤ 1256/1000*W.rootError)]
  unfold W.stageFee at e
  linarith only [e,mul_le_mul_of_nonneg_left eh (sqrt_nonneg W.rootError)]

#print axioms W.stage_cost
#print axioms two_prices
#print axioms Tuning.stage_mean
end MIPStar.GapFormal.ScalePrice

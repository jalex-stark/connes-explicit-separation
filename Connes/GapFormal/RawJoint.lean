import Connes.GapFormal.RawAggregate
import Connes.GapFormal.RawPayment

/-! costscaleprice.tex. First-game joint cost and integration. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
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


open Real Ramp BridgeLift Block
variable [Field F] (S : Scan F ι) {X : Op ι} (h : 0 ≤ X)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Movement allowance for the raw incidence and collision rates (sec:scaleprice). -/
def margin (x y : ℝ) := 3/1000*x+44/1000*y
/-- Quadratic joint expense with the raw movement allowance (sec:scaleprice). -/
def bill (x y : ℝ) :=
  span*(Bill.combined*x^2 + 2*ce*√(2/t)*x*margin x y + (ce+cv)*(margin x y)^2)

/-- The raw movement allowance is nonnegative (sec:scaleprice). -/
lemma margin_nn {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : 0 ≤ margin x y := by
  unfold margin
  positivity

/-- Pay the raw quadratic expense with the two linear coefficients (sec:scaleprice). -/
lemma linear_price {x y : ℝ} (p : 0 ≤ x) (k : 0 ≤ y) :
    bill x y ≤ 22*x^2+16/10*y^2 := by
  have g : √(2/t) ≤ 367608/1000000 := by rw [sqrt_le_iff]; norm_num [t]
  have q := mul_le_mul_of_nonneg_left g
    (mul_nonneg span_pos.le (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ce_pos.le)
      (mul_nonneg p (margin_nn p k))))
  have s := sq_nonneg ((165/100)*x-y)
  unfold bill
  norm_num [span,Bill.combined,ce,cv,mult,z,lam,θ,β,t,margin] at q ⊢
  linarith only [q,s,sq_nonneg x,sq_nonneg y]

/-- JointPrice cost at the actual eigenvalues (sec:scaleprice). -/
def JointPrice : Prop :=
  ∀ {X : Op ι} (h : 0 ≤ X) (Q : Grid), Fits Q (Ramp.spectra S h) →
    ce*β^2*Q.avg (fun u => energy S (Ramp.total S h u)) + cv*β^2*Q.avg (Ramp.spread S h) ≤
      bill (√(2*tr (C₁ * X^2))) (√(energy S X))
/-- Spectral incidence estimate still needed for the joint bound (sec:scaleprice). -/
def Moves : Prop :=
  ∀ {H : Op ι} (h : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S h) →
    √(Q.normInt (betweenPt S h)) ≤ margin (√(D₀ S H)) (√(energy S H))

/-- Derive the first-game joint price from the motion estimate (sec:scaleprice). -/
theorem from_motion (m : Moves S) : JointPrice S := by
  intro H h Q k
  have b := m h Q k
  have a := (move_energy S h Q).trans (add_le_add (sqrt_le_sqrt (point_energy S h k)) b)
  have r := joint_scalar (A_pos S H) (margin_nn (sqrt_nonneg _) (sqrt_nonneg _)) (A_cap S h)
    a (sqrt_le_iff.mp b).2 (within_end S h k)
  have j := mul_le_mul_of_nonneg_left r span_pos.le
  unfold bill
  change _ ≤ span * (Bill.combined * (√(D₀ S H))^2 + _ + _)
  rw [sq_sqrt (D_pos S h)]
  refine le_trans (le_of_eq ?_) j
  rw [← Grid.norm_add,← show Ramp.spread S h =
    (fun u => withinPt S h u + betweenPt S h u) from funext (split_spread S h)]
  rw [show span = Fee.β^2*Ramp.scale by unfold span Ramp.scale; ring]
  rw [← Q.rescale (Ramp.spread S h),← Q.rescale (fun u => energy S (Ramp.total S h u))]
  ring

#print axioms linear_price
#print axioms from_motion
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

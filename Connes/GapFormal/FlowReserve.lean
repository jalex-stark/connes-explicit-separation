import Connes.GapFormal.FlowShare

/-! costreuse.tex. Reserve inequality and gain recursion under the trace. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Penalty

/-- Scalar slack below the affine slope (sec:reuse). -/
def complement : ℝ → ℝ := β • (1:ℝ → ℝ) - id

/-- Evaluate the scalar slack at one point (sec:reuse). -/
lemma complement_at (x : ℝ) : complement x = β-x := by
  simp [complement]

/-- Applying the scalar slack after a spectral function gives the operator slack (sec:reuse). -/
lemma slack_fc (f : ℝ → ℝ) :
    fc a (complement ∘ f) = slack (fc a f) := by
  have h : complement ∘ f = β • (1:ℝ → ℝ) - f := rfl
  rw [h,map_sub,map_smul,map_one,slack]

/-- Bound the sum of the two reserved squares in operator order (sec:reuse). -/
lemma reserve_order :
    fc a first * fc a first + decay • (slack (fc a second) * slack (fc a second)) ≤
      slack X * slack X := by
  have e : fc a (first*first + decay • ((complement ∘ second)*(complement ∘ second))) ≤
      fc a (complement*complement) := by
    apply fc_le
    intro i
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      complement_at]
    simpa only [pow_two] using paired_square (eig a i)
  rw [map_add,map_mul,map_smul,map_mul,slack_fc,map_mul] at e
  have h : fc a complement = slack X := by rw [complement,map_sub,map_smul,map_one,fc_id,slack]
  rwa [h] at e

/-- Trace the reserve inequality against the price (sec:reuse). -/
lemma reserve_price {P : Op ι} (h : 0 ≤ P) :
    tr (P*(fc a first*fc a first)) + decay*cost P (fc a second) ≤ cost P X := by
  have e := bound_right (reserve_order a) h
  rw [Matrix.mul_add,Matrix.mul_smul,tr_add,tr_smul] at e
  exact e

include a in
/-- Separate the clipped reward and retained deficit in the spectral gain (sec:reuse). -/
lemma cash_eq : spectral cash X =
    spectral clipped X - Penalty.fee*spectral deficit X := by
  have e : cash = clipped - Penalty.fee • deficit := rfl
  rw [spectral_eq a,spectral_eq a,spectral_eq a,e,map_sub,map_smul,tr_sub,tr_smul]

/-- Lift the scalar return bound to a trace inequality (sec:reuse). -/
lemma reward_return :
    spectral clipped X ≤ spend*tr ((1-X)*(fc a first*fc a first)) +
      decay*spectral cash (fc a second) := by
  have e : fc a clipped ≤ fc a (spend • (first*first*first) + decay • (cash ∘ second)) := by
    apply fc_le
    intro i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
      pow_succ,pow_zero,one_mul] using return_scalar (eig a i)
  rw [spectral_eq a,spectral_eq (fc_second a),fc_comp,← Matrix.mul_assoc,first_support]
  apply le_trans (mono e)
  rw [map_add,map_smul,map_smul,map_mul,map_mul,tr_add,tr_smul,tr_smul]

#print axioms reserve_price
#print axioms reward_return
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

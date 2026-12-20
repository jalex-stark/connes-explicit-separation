import Connes.GapFormal.FlowStatic

/-! costcairn.tex and costreuse.tex. Higher insertion weight for long raw reports. -/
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


/-- Higher insertion multiplier used with raw line reports (sec:cairn). -/
def big : ℝ := 165/100
/-- Adjusted energy coefficient for the raw comparison (sec:cairn). -/
def billCE := big/(2*θ)+(1-z)*lam/4
/-- Coefficient of the raw retained deficit (sec:cairn). -/
def billFee := big/(2*θ)
/-- Upper branch of the gain with the raw deficit price (sec:cairn). -/
def billHigh (y : ℝ) := Penalty.mid y-billFee*(y-1+keep)^2

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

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

#print axioms billExists_max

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

#print axioms billPotential_shift

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

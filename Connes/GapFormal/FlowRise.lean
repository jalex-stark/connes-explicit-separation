import Connes.GapFormal.FlowShift

/-! Local nondecrease in costreuse.tex, with a quadratic remainder
that depends on the fixed insertion. -/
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

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (P T Y : Op ι)


/-- Coefficient controlling the quadratic remainder of the potential (sec:reuse). -/
def remainderCost := θ*radius ι*sqF Y + tr (P*(Y*Y))/2 + θ*ce*energy S Y + mult/2*sqF Y

/-- First order lower bound for the change of potential (sec:reuse). -/
def rate {T : Op ι} (a : 0 ≤ T) (Y : Op ι) :=
  tr (P*(slack T*Y)) - θ*tr (fc a demand*Y) - 2*θ*ce*energyPair S T Y + mult*saved S a Y

/-- Bound the change of potential from below through second order (sec:reuse). -/
theorem potential_shift (p : 0 ≤ P) (a : T ∈ domain ι) (b : 0 ≤ Y)
    (s : ℝ) (d : T+s • Y ∈ domain ι) :
    potential S P T + s*rate S P a.1 Y - s^2*remainderCost S P Y ≤
    potential S P (T+s • Y) := by
  have h := mul_le_mul_of_nonneg_left (reward_shift T Y s a d) θ_pos.le
  have e := mul_le_mul_of_nonneg_left (correction_shift S a.1 Y s d.1)
    (by norm_num [mult] : 0 ≤ mult/2)
  unfold potential rate remainderCost
  rw [cost_shift P T Y s p a.1 b,energy_shift]
  linarith only [h,e]

/-- One-sided joint estimate needed from the whole and separate tests (sec:reuse). -/
def Sufficient (P : Op ι) : Prop :=
  ∀ {T B : Op ι} {V : Action F ι} (a : 0 ≤ T), Choice S T B V → 0 < payoff S T B V →
    θ*tr ((1-T)*(B*B)) ≤ tr (P*(slack T*(B*B))) -
      mult*energyPair S T (B*B) + mult*saved S a (B*B)

#print axioms potential_shift
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

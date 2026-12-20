import Connes.GapFormal.PointTests

/-! costflow.tex eq:split and costwhole.tex. The separate and
whole tests have identical mass and penalty terms. -/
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

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)


/-- Mean trace reward after pinching (eq:split). -/
def after (S : Scan F ι) (T X : Op ι) := readings S fun P =>
  tr ((1-T)*(pinch P X*pinch P X))

namespace Choice
include k

/-- Test the optimizer with an individual positive input (eq:split). -/
lemma point (Y : Op ι) (p : 0 ≤ Y) :
    tr ((1-T)*(Y*Y)) - lam*least S Y ≤ u₀*(tr Y)^2 := by
  have e := k.test p (best_valid S Y)
  rwa [payoff,p.posSemidef.isHermitian.eq] at e

/-- Apply the homogeneous comparison separately to the outcome blocks (eq:split). -/
lemma individual (P : Projectors F ι) :
    tr ((1-T)*(pinch P B * pinch P B)) - lam*(∑ i, least S (part P B i)) ≤
    u₀ * ∑ i, tr (P.E i*B)^2 := by
  have e := sum_le_sum (s := univ) fun i _ => k.point _ (part_pos B P k.pos i)
  simp only [sum_sub_distrib,← Finset.mul_sum,← tr_sum,part_sum,part_mass] at e
  exact e

/-- Apply the comparison once to the entire pinching (eq:split). -/
lemma joint (P : Projectors F ι) (g : 0 < u₀) :
    tr ((1-T)*(pinch P B * pinch P B)) - lam*least S (pinch P B) ≤ u₀ := by
  simpa only [pinch_total,k.normalized g,one_pow,mul_one] using k.point _ (pinch_pos P k.pos)

/-- Obtain both averaged tests with the same pinched reward (eq:split). -/
theorem tests (g : 0 < u₀) :
    after S T B - lam*pieces S B ≤ u₀*collision S B ∧
      after S T B - lam*whole S B ≤ u₀ := by
  have f := readings_mono S (fun P => k.individual P)
  have e := readings_mono S (fun P => k.joint P g)
  simpa only [after,pieces,collision,whole,readings,Draw.sub,Draw.scale,Draw.const]
    using And.intro f e

#print axioms tests
end Choice
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

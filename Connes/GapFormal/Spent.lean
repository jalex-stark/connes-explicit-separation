import Connes.GapFormal.GeometricTrace
import Connes.GapFormal.JointOrder

/-! Dinur/paper/costweighted.tex. The remaining primary effect is
the geometric average of I−M. Its complement is N in eq:bothprice. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
local notation "Pts" => (Draw.uniform (Point F))

/-- Complement of the geometrically averaged surviving effect (eq:bothprice). -/
def spent := 1 - geo S (1-lossOp S)
/-- Geometric average after the initial line pinching (eq:bothprice). -/
def tau (X : Op ι) := geo S (D S X)

/-- The original leakage is local to the primary measurements (eq:bothprice). -/
lemma loss_local : Local S (lossOp S) := by
  intro Z hz
  unfold lossOp
  apply Commute.symm
  refine mix_comm (Pts) _ fun x => mix_comm (Pts) _ fun y =>
    mix_comm (S.lines x) _ fun w => ?_
  unfold errorOp
  refine (Commute.one_right _).sub_right (sum_commutes _ _ fun c => ?_)
  exact (pinch_commutes (S.P x w) _ (hz x w) (mean_comm S hz y c)).pow_right 2

/-- The surviving effect is local (eq:bothprice). -/
lemma keep_local : Local S (1-lossOp S) :=
  fun Z hz => (Commute.one_left _).sub_left (loss_local S Z hz)

/-- The spent effect is local (eq:bothprice). -/
lemma spent_local : Local S (spent S) :=
  fun Z hz => (Commute.one_left _).sub_left (geo_local S _ (keep_local S) Z hz)

/-- The spent effect is positive (eq:bothprice). -/
lemma spent_pos : 0 ≤ spent S :=
  sub_nonneg.mpr (geo_bound S (sub_le_self _ (lossOp_pos S)))

/-- The spent effect is at most the identity (eq:bothprice). -/
lemma spent_le : spent S ≤ 1 :=
  sub_le_self _ (geo_pos S (sub_nonneg.mpr (lossOp_le S)))

/-- Initial pinching followed by geometric averaging preserves positivity (eq:bothprice). -/
lemma tau_pos {X : Op ι} (h : 0 ≤ X) : 0 ≤ tau S X := geo_pos S (D_pos S X h)

/-- Express the unspent part as a geometric average (eq:bothprice). -/
lemma one_spent : 1 - spent S = geo S (1-lossOp S) := sub_sub_cancel _ _

/-- Separate the first step of the surviving effect (eq:bothprice). -/
lemma unroll :
    1-spent S = (1-α) • (1-lossOp S) + α • L S (1-spent S) := by
  rw [one_spent]; exact geo_eq S _

/-- The discounted difference of the spent effect includes the primary variance (eq:bothprice). -/
lemma step_spent :
    step S (spent S) = (1-α) • lossOp S + α • variance (primary S) := by
  rw [spent,map_sub,step_geo,step_eq,L_one]
  module

/-- Express the spent effect by the leakage and variance prices (eq:bothprice). -/
theorem price_spent :
    spent S = geo S (lossOp S + Fee.d • variance (primary S)) := by
  apply step_inj S
  rw [step_spent,step_geo,smul_add,smul_smul]
  have e : (1-α)*Fee.d = α := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]
  rw [e]

open HS
/-- Transfer the spent effect across the trace to the averaged input (eq:bothprice). -/
theorem spent_trace (X : Op ι) :
    tr (D S (spent S)*X) = tr (lossOp S * tau S X) +
      Fee.d * tr (variance (primary S) * tau S X) := by
  rw [D_trace,price_spent,geo_trace,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul,tau]

#print axioms spent_local
#print axioms spent_pos
#print axioms spent_le
#print axioms spent_trace
end Channel
end MIPStar.GapFormal.ScalePrice

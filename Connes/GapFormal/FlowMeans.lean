import Connes.GapFormal.FlowRefund

/-! costweighted.tex eq:deduct and costreuse.tex with costflow.tex, eq:stopflow. The incoming
common-action energy and an explicit terminal action. -/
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

variable (T X : Op ι) (V : Action F ι)


/-- Trace contribution of the difference between the two averaging channels (eq:deduct). -/
def drift := tr (X * (D S X - L S X))

/-- The directional correction is nonnegative (eq:deduct). -/
lemma drift_nn (a : 0 ≤ X) : 0 ≤ drift S X :=
  positive_pair a (sub_nonneg.mpr (compare_channels S X a))

/-- Evaluate the reduction for the mean action itself (eq:deduct). -/
lemma self_refund (a : Xᴴ = X) {M : Op ι} (m : Mᴴ = M) :
    refund X M M = 2*tr (X*(M*X*M)) - tr (M*1*M*(X*X)) := by
  rw [refund,effect_square X m,a]
  simp only [Matrix.mul_assoc]

/-- Expand the mean channel trace as a sum over point effects (eq:deduct). -/
lemma L_pair :
    tr (X*L S X) = (Pts).E (fun x => ∑ i, tr (X*(S.M x).E i*X*(S.M x).E i)) := by
  simp only [L,← m_left,mixed_trace,Matrix.mul_sum,tr_sum,Matrix.mul_assoc]

/-- Compute the exact effort for the primary common action (eq:deduct). -/
lemma effort_mean (a : Xᴴ = X) :
    2*effort S X (primary S) = 2*energy S X + 2*drift S X - tr (C₁*(X*X)) := by
  have h : (Pts).E (fun x => ∑ i, refund X ((S.M x).E i) (primary S x i)) =
      2*tr (X*L S X)-tr (L S 1*(X*X)) := by
    simp only [primary,self_refund X a (mean_star _ _ _),L,← m_left,← m_right,
      mixed_trace,Matrix.mul_sum,Matrix.sum_mul,tr_sum,sum_sub_distrib]
    simp only [← Finset.mul_sum,
      Draw.scale,Draw.sub]
  rw [effort_eq _ _ _ a,h,L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub,
    energy,drift,Matrix.mul_sub,tr_sub]
  ring

/-- Bound the reduction for any common action by a mean sandwich (eq:deduct). -/
lemma refund_cap (b : 0 ≤ X) {M U : Op ι} (m : Mᴴ = M) (h : Uᴴ = U) :
    refund X M U ≤ tr (X*M*X*M) := by
  have g := sqF_nn (sandwich b M - sandwich b U)
  rw [diff,sand_sq b m,sand_sq b h,sand_dot b m] at g
  have e := tr_sq_le (X*U)
  rw [← Matrix.mul_assoc] at e
  unfold refund
  linarith only [g,e]

/-- Every common action pays for the energy and directional correction (eq:deduct). -/
lemma incoming (b : 0 ≤ X) (v : Valid V) :
    energy S X + drift S X ≤ 2*effort S X V := by
  rw [energy,drift,Matrix.mul_sub,tr_sub,effort_eq S X V b.posSemidef.isHermitian.eq,L_pair]
  rw [sub_add_sub_cancel]
  exact sub_le_sub_left (Draw.mono _ fun x => sum_le_sum fun i _ =>
    refund_cap X b (mean_star S x i) (v.herm x i)) _

#print axioms effort_mean
#print axioms incoming
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

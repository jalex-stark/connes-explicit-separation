import Connes.GapFormal.RampVariance

/-! costscaleprice.tex. Reduce the linear price inequality to the
static comparison and the joint block and incidence estimate. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

open Real
local notation "C₁" => (Channel.variance (primary S))

/-- Compute energy by averaging off-diagonal squared norms (sec:scaleprice). -/
lemma energy_off (a : Xᴴ = X) : energy S X =
    (Pts).E (fun x => (S.lines x).E (fun l => sqF (off (S.P x l) X))) := by
  simp only [energy,D,← m_left,mixed_trace,off_sq,← diag_dot,Draw.sub,Draw.const]
  simp only [sqF,dot,a]

/-- The energy of a positive input is nonnegative (sec:scaleprice). -/
lemma en_pos (a : 0 ≤ X) : 0 ≤ energy S X := by
  rw [energy_off S a.posSemidef.isHermitian.eq]
  exact Draw.nn _ fun _ => Draw.nn _ fun _ => sqF_nn _

/-- The variance trace against an input square is nonnegative (sec:scaleprice). -/
lemma var_pos (a : 0 ≤ X) : 0 ≤ tr (C₁ * X^2) :=
  positive_pair (Player.primary_pos _) (Channel.sq_pos a.posSemidef.isHermitian.eq)

/-- Joint cost at the actual eigenvalues (sec:scaleprice). -/
def Joint : Prop :=
  ∀ {X : Op ι} (h : 0 ≤ X) (Q : Grid), Fits Q (spectra S h) →
    ce*β^2*Q.avg (fun u => energy S (total S h u)) + cv*β^2*Q.avg (spread S h) ≤
      expense (√(2*tr (C₁ * X^2))) (√(energy S X))

/-- Combine the static and joint bounds into a linear trace estimate (sec:scaleprice). -/
theorem paid {K : Op ι} (p : 0 ≤ K) (s : Static S K) (j : Joint S) (a : 0 ≤ X) :
    Paid (tr (X^2)) (tr (C₁ * X^2)) (energy S X) (tr (K*tau S (X^2))) := by
  apply Bill.pay (var_pos S a) (en_pos S a)
  obtain ⟨Q,b,d⟩ := from_static S a s
  unfold digest at d
  rw [score_total S a b,Grid.add,Grid.mul,Grid.mul] at d
  linarith only [d,j a Q b,charge S a b p]

/-- Specialize the integrated comparison to the charge of a player (sec:scaleprice). -/
theorem from_joint {f : A → Point F → F} (m : Player S f)
    (s : Static S (chargeOp m)) (j : Joint S) : TraceBound m := by
  intro Y l
  simpa only [pow_two] using paid S (charge_pos m) s j l

#print axioms from_joint
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice

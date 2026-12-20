import Connes.GapFormal.DecodeVector

/-! costrank.tex. The opposite covariance bound by contraction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (u : Point F → B → ℝ) (p : Line F → F → B → ℝ)


/-- Mean squared distance of incident point and report vectors (sec:directions). -/
def jointDist := (Lns).E fun w => (Par).E fun t => dist (u (run w t)) (p w t)
/-- Mean squared mass of the report vectors (sec:directions). -/
def secondMoment := (Lns).E fun w => (Par).E fun t => mass (p w t)

/-- Expand the joint squared distance using the two masses and joint pairing (sec:directions). -/
lemma joint_dist_eq :
    jointDist u p = (Pts).E (fun x => mass (u x))+secondMoment p-2*jointMean u p := by
  simp only [jointDist,dist_eq,Draw.sub,Draw.add,Draw.scale,on_point (fun x => mass (u x))]
  rfl

/-- Averaging within lines cannot increase the second moment (sec:directions). -/
lemma group_mass :
    (Lns).E (fun w => mass (groupMean p w)) ≤ secondMoment p :=
  (Lns).mono fun w => avg_mass (Par) (p w)

/-- Bound total fluctuation minus twice covariance by the joint squared distance
(sec:directions). -/
lemma cov_lower : totalVar u p - 2*cov u p ≤ jointDist u p := by
  have i := dist_pos (meanV (Pts) u) (overall p)
  rw [dist_eq] at i
  rw [joint_dist_eq]
  unfold totalVar fluct cov
  change _ + (_ - mass (overall p)) - _ ≤ _
  linarith only [group_mass p,i]

#print axioms cov_lower
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.BlockEnergy
import Connes.GapFormal.BlockScan
import Connes.GapFormal.BlockScalar

/-! costscaleprice.tex, joint cost with exact splitting of the
conditional and between-point variances. -/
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

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

open Real

/-- For Hermitian inputs the squared Frobenius norm is the trace of the square (sec:scaleprice). -/
lemma sq_trace (k : 0 ≤ X) : sqF X = tr (X^2) := by
  rw [sqF,dot,k.posSemidef.isHermitian.eq,pow_two]

/-- Split total spread into within-point and between-point variance (sec:scaleprice). -/
lemma split_spread (u : ℝ) : Ramp.spread S h u = withinPt S h u + betweenPt S h u := by
  have k (x : Point F) (l : Line F) : 0 ≤ test h (S.P x l) u := cut_nn _ _
  rw [Ramp.spread,withinPt,betweenPt,varM]
  simp only [cond,varM,Draw.sub,sq_trace (k _ _),pre]
  rw [← sq_trace (total_pos S h u)]
  unfold Ramp.total atPoint bary
  abel

/-- Spectral incidence estimate still needed for the joint bound (sec:scaleprice). -/
def Motion : Prop :=
  ∀ {H : Op ι} (h : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S h) →
    √(Q.normInt (betweenPt S h)) ≤ wedge (√(D₀ S H)) (√(energy S H))

/-- Obtain the joint price from the bound on movement between points (sec:scaleprice). -/
theorem from_motion (m : Motion S) : Joint S := by
  intro H h Q k
  have b := m h Q k
  have a := (move_energy S h Q).trans (add_le_add (sqrt_le_sqrt (point_energy S h k)) b)
  have r := joint_scalar (A_pos S H) (wedge_nn (sqrt_nonneg _) (sqrt_nonneg _)) (A_cap S h)
    a (sqrt_le_iff.mp b).2 (within_end S h k)
  have j := mul_le_mul_of_nonneg_left r span_pos.le
  unfold expense
  change _ ≤ span * (Bill.combined * (√(D₀ S H))^2 + _ + _)
  rw [sq_sqrt (D_pos S h)]
  refine le_trans (le_of_eq ?_) j
  rw [← Grid.norm_add,← show Ramp.spread S h =
    (fun u => withinPt S h u + betweenPt S h u) from funext (split_spread S h)]
  rw [show span = Fee.β^2*Ramp.scale by unfold span Ramp.scale; ring]
  rw [← Q.rescale (Ramp.spread S h),← Q.rescale (fun u => energy S (Ramp.total S h u))]
  ring

#print axioms split_spread
#print axioms from_motion
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

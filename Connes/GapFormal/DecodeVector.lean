import Connes.GapFormal.DecodeYoung

/-! costrank.tex. Joint covariance with the conditional rank vector. -/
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


/-- Mean rank vector along each line (sec:directions). -/
def groupMean (w : Line F) := meanV (Par) (p w)
/-- Mean pairing of the point vector and the report vector on incidences (sec:directions). -/
def jointMean := (Lns).E fun w => (Par).E fun t => inner (u (run w t)) (p w t)
/-- Overall mean of the line rank vectors (sec:directions). -/
def overall := meanV (Lns) (groupMean p)
/-- Excess joint pairing over the pairing of the means (sec:directions). -/
def cov := jointMean u p - inner (meanV (Pts) u) (overall p)
/-- Sum of point and line mean fluctuations (sec:directions). -/
def totalVar := fluct (Pts) u + fluct (Lns) (groupMean p)
/-- Mean of the fluctuations within individual lines (sec:directions). -/
def internalVar := (Lns).E fun w => fluct (Par) (p w)

/-- Control the covariance contribution from variation within a line (sec:directions). -/
lemma fine :
    2*(jointMean u p - (Lns).E fun w =>
        (Par).E fun t => inner (u (run w t)) (groupMean p w)) ≤
    slack*fluct (Pts) u + slack⁻¹*internalVar p := by
  have k := (Lns).mono fun w => fine_line (Par) (fun t => u (run w t)) (p w) (meanV (Pts) u)
  rw [Draw.scale,Draw.sub,Draw.add,Draw.scale,Draw.scale,
    on_point (fun x => dist (u x) (meanV (Pts) u)),avg_dist] at k
  exact k

/-- Combine the incidence and within-line covariance bounds (sec:directions). -/
theorem cov_upper [CharP F 2] (q : Fintype.card F = 2^18) :
    2*cov u p ≤ (radius+slack)*totalVar u p + slack⁻¹*internalVar p := by
  have k := fine u p
  have h := coarse q u (groupMean p)
  have i := mul_nonneg slack_ok.le (fluct_pos (Lns) (groupMean p))
  unfold cov totalVar overall
  linarith only [k,h,i]

#print axioms cov_upper
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice

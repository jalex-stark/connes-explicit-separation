import Connes.GapFormal.BlockAverage
import Connes.GapFormal.BlockOffCost

/-! costscaleprice.tex joint cost. Conditional variance estimates. -/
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

variable {H : Op ι} (h : 0 ≤ H) (p : Draw A) (T : A → Projectors F ι)

/-- Variance of the cutoff conditional on the point (sec:scaleprice). -/
def cond (u : ℝ) := varM p (fun i => test h (T i) u)

/-- Expected integrated separation is twice the integrated conditional variance (sec:scaleprice). -/
lemma sep_mean : p.E (fun i => p.E (fun j => sep h (T i) (T j) Q)) =
    2 * Q.normInt (cond h p T) := by
  unfold sep cond
  simp_rw [← Grid.norm_draw,two_draws,Grid.norm_mul]

include h in
/-- Average discarded cost is at most twice average change (sec:scaleprice). -/
lemma lost_cap : avglost p T H ≤ 2*avgfull p T H := by
  simp only [avglost,avgfull,← Draw.scale]
  exact p.mono fun i => p.mono fun j => lost_le h (T i) (T j)

variable (k : ∀ i j, Paired (pinch_pos (T i) h) (pinch_pos (T j) h) Q)
include k

/-- Apply the blended estimate to the integrated conditional variance (sec:scaleprice). -/
lemma cond_bound : Q.normInt (cond h p T) ≤ blend*avgfull p T H := by
  have g := p.mono fun i => p.mono fun j => rampdist h (T i) (T j) (k i j)
  simp only [sep_mean,Draw.scale] at g
  unfold avgfull
  linarith only [g]

/-- Retain the discarded cost deduction in the variance estimate (sec:scaleprice). -/
lemma cond_lost :
    2*Q.normInt (cond h p T) ≤ 2*avgfull p T H - (1-1/t)*avglost p T H := by
  have g := p.mono fun i => p.mono fun j => rampends h (T i) (T j) (k i j)
  simp only [sep_mean,Draw.sub,Draw.scale] at g
  exact g

#print axioms cond_bound
#print axioms cond_lost
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.HarmonicLeak

/-! costblock.tex eq:blockloss for a fixed first prompt. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


/-- Squared norm minus the correlation preserved by the mean channel (eq:blockloss). -/
def loss (Z : Op ι) := sqF Z - tr (Z*L S Z)
/-- Integrated loss of the embedded pinching (eq:blockloss). -/
def charge := Q.avg (fun u => loss S (sample Q h P u))
/-- Mean trace of the pinching defects weighted by the squared input (eq:blockloss). -/
def spill (H : Op ι) := (Pts).E (fun x => ∑ i, tr (defectOp P ((S.M x).E i)*H^2))

/-- Separate the pinched mass from the integrated preserved correlation (eq:blockloss). -/
lemma charge_eq (k : Rule Q h P) :
    charge Q h P S = tr (pinch P H * pinch P H) -
      Q.avg (fun u => tr (sample Q h P u*L S (sample Q h P u))) := by
  have e := norm_moment _ Q k.total 1
  simp only [Matrix.mul_one] at e
  unfold charge loss
  rw [Grid.sub]
  congr 1
  unfold sample
  exact e.trans (by rw [sqF,dot,(pinch_pos P h).posSemidef.isHermitian.eq])

/-- The defect price covers the integrated loss from using separate outcomes (eq:blockloss). -/
lemma sum_loss (k : Rule Q h P) :
    Q.avg (fun u => tr (sample Q h P u*L S (sample Q h P u))) -
      ∑ i, Q.avg (fun u => tr (slice Q h P i u*L S (slice Q h P i u))) ≤ spill P S H := by
  simp only [L_pair,Grid.draw,Grid.sum,← Draw.sum,← Draw.sub,spill]
  apply Draw.mono
  intro x
  rw [sum_comm,← sum_sub_distrib]
  exact sum_le_sum fun i _ => leak_mean Q h P k (mean_star S x i)

/-- Pay for the separate tests by the common loss and defect price (eq:blockloss). -/
lemma piece_price (k : Rule Q h P) :
    2*(∑ i, least S (Flow.part P H i)) ≤ charge Q h P S + spill P S H := by
  have e := sum_le_sum (s := univ) fun i _ =>
    common_upper (Flow.part_pos H P h i) Q S (k.piece i)
  rw [← Finset.mul_sum,sum_sub_distrib,← tr_sum,part_sum] at e
  have l := sum_loss Q h P S k
  rw [charge_eq Q h P S k]
  unfold slice at l
  linarith only [e,l]

/-- Pay for the whole test using the common loss alone (eq:blockloss). -/
lemma whole_price (k : Rule Q h P) :
    2*least S (pinch P H) ≤ charge Q h P S := by
  rw [charge_eq Q h P S k]
  exact common_upper _ Q S k.total

#print axioms piece_price
#print axioms whole_price
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

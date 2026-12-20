import Connes.GapFormal.BlockMean
import Connes.GapFormal.BlockTotals
import Connes.GapFormal.BlockOff

/-! costramp.tex. Average of the two oriented discarded ends controls
the energy at the point mean. -/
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

variable {H : Op ι} (h : 0 ≤ H) (P R : Projectors F ι)

/-- Each outcome projector commutes with the spectral cutoff of its pinching (sec:ramp). -/
lemma commute_cut (u : ℝ) (i : F) :
    P.E i * test h P u = test h P u * P.E i :=
  cut_comm (pinch_pos P h) ((pinch_left P H i).trans (pinch_right P H i).symm) u

/-- Oriented sum of discarded block costs (sec:ramp). -/
def frontCost (H : Op ι) (P R : Projectors F ι) :=
  ∑ i, sqF (front H (P.E i) (R.E i))

/-- Both orientations of discarded costs give the total lost mass (sec:ramp). -/
lemma lost_eq (H : Op ι) :
    lost H P R = frontCost H P R + frontCost H R P := by
  simp only [lost,ends,sum_add_distrib,frontCost]

/-- Bound off-diagonal cutoff energy using the opposite discarded blocks (sec:ramp). -/
lemma front_bound (k : Fits Q (eig (pinch_pos R h))) :
    Q.normInt (fun u => sqF (off P (test h R u))) ≤ (2/t) * frontCost H R P := by
  refine (Q.norm_mono fun u => off_bound (cut_nn _ u) P R (commute_cut h R u)).trans_eq ?_
  rw [Grid.norm_mul,Grid.norm_sum,frontCost,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [front_moment _ (pinch_right R H i) k]
  ring

variable (p : Draw A) (T : A → Projectors F ι)

/-- Average discarded costs over two independent prompts (sec:ramp). -/
def avglost (H : Op ι) := p.E fun i => p.E fun j => lost H (T i) (T j)

/-- The two orientations contribute equally under independent sampling (sec:ramp). -/
lemma symmetric (H : Op ι) :
    avglost p T H = 2 * p.E (fun i => p.E fun j => frontCost H (T j) (T i)) := by
  simp only [avglost,lost_eq,Draw.add,two_mul]
  rw [p.flip p (fun i j => frontCost H (T i) (T j))]

/-- Bound integrated off-diagonal energy of the mean by average discarded cost (sec:ramp). -/
lemma off_cost (k : ∀ i, Fits Q (eig (pinch_pos (T i) h))) :
    Q.normInt (fun u => p.E (fun i =>
      sqF (off (T i) (mix p.w fun j => test h (T j) u)))) ≤ avglost p T H/t := by
  have g (u : ℝ) := p.mono fun i =>
    off_mean p (fun j => test h (T j) u) (T i)
  refine (Q.norm_mono g).trans ?_
  simp only [Grid.norm_draw,symmetric]
  refine (p.mono fun i => p.mono fun j => front_bound h (T i) (T j) (k j)).trans_eq ?_
  simp only [Draw.scale]
  ring

#print axioms off_cost
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

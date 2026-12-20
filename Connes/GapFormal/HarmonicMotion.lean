import Connes.GapFormal.HarmonicBudget

/-! costblock.tex, variation between points by incidence. -/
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

open Real Curve
variable (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)


/-- Embedded image array on incident point and line pairs (sec:flow). -/
def observed (u : ℝ) (x : Point F) (w : Line F) := sample Q h (S.P x w) u

variable (l : S.lines = through c)
include l

/-- Identify the prompt change with between-point variance (sec:flow). -/
lemma change_eq (u : ℝ) : Prompt.change c (observed Q h S u) = variety Q h S u := by
  unfold variety atX barycenter
  rw [l]
  rfl

/-- Identify conditional point loss with within-point variance (sec:flow). -/
lemma points_eq (u : ℝ) : Prompt.pointLoss c (observed Q h S u) = intra Q h S u := by
  simp only [intra,l]
  rfl

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the integrated incidence estimate to the image array (sec:flow). -/
lemma overall :
    √(Q.avg (variety Q h S)) ≤
      √(Q.avg (fun u => Prompt.lineLoss c (observed Q h S u))) +
      √(W.s₀ * (Q.avg (variety Q h S) + Q.avg (intra Q h S))) := by
  have g := lift_avg Q (fun u => Prompt.motion c (observed Q h S u) q)
    (fun _ => Prompt.lines_nn _ _) (fun _ => mul_nonneg (by norm_num [W.s₀])
      (add_nonneg (Prompt.change_nn _ _) (Prompt.points_nn _ _)))
  simpa only [change_eq Q h S c l,points_eq Q h S c l,Grid.mul,Grid.add] using g

#print axioms overall
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

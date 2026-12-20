import Connes.GapFormal.HarmonicJensen

/-! costblock.tex, conditional and unconditional second moments. -/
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

open Real
variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)


/-- Conditional J_x in the finite realization of the embedding (sec:flow). -/
def barycenter (u : ℝ) := mix p.w (fun j => sample Q h (T j) u)
/-- Conditional variance of the embedded samples (sec:flow). -/
def scatter (u : ℝ) := varM p (fun j => sample Q h (T j) u)
/-- Conditional mismatch of the mean image (sec:flow). -/
def gapCost (u : ℝ) := localCost p T (barycenter Q h p T u)

/-- The mean image is positive (sec:flow). -/
lemma bary_nn (u : ℝ) : 0 ≤ barycenter Q h p T u :=
  mix_nn p.pos _ fun _ => sample_pos Q h _ u

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Conditional mean of the images at each point (sec:flow). -/
def atX (u : ℝ) (x : Point F) := barycenter Q h (S.lines x) (S.P x) u
/-- Overall mean of the images (sec:flow). -/
def center (u : ℝ) := mix (Pts).w (atX Q h S u)
/-- Mean conditional variance within points (sec:flow). -/
def intra (u : ℝ) := (Pts).E fun x => scatter Q h (S.lines x) (S.P x) u
/-- Variation of the conditional means between points (sec:flow). -/
def variety (u : ℝ) := varM (Pts) (atX Q h S u)
/-- Mean mismatch evaluated at the individual point means (sec:flow). -/
def selfCost (u : ℝ) := (Pts).E fun x => gapCost Q h (S.lines x) (S.P x) u
/-- Loss evaluated at the overall mean image (sec:flow). -/
def budget (u : ℝ) := loss S (center Q h S u)

/-- The within-point variance is nonnegative (sec:flow). -/
lemma intra_nn (u : ℝ) : 0 ≤ intra Q h S u := (Pts).nn fun _ => mpos _ _
/-- The between-point variance is nonnegative (sec:flow). -/
lemma variety_nn (u : ℝ) : 0 ≤ variety Q h S u := mpos _ _
/-- The local mismatch average is nonnegative (sec:flow). -/
lemma self_nn' (u : ℝ) : 0 ≤ selfCost Q h S u := (Pts).nn fun _ => local_nn _ _ _
/-- The overall mean image is positive (sec:flow). -/
lemma center_nn (u : ℝ) : 0 ≤ center Q h S u := mix_nn (Pts).pos _ fun _ => bary_nn _ _ _ _ _

/-- Bound root loss at the overall mean by local mismatch and movement (sec:flow). -/
lemma budget_cap (u : ℝ) :
    √(budget Q h S u) ≤ √(selfCost Q h S u) + √(variety Q h S u) := by
  rw [budget,loss_eq S (center_nn Q h S u).posSemidef.isHermitian.eq,variety,← Block.centered]
  exact (Pts).lift_add (fun x => local_move (S.lines x) (S.P x)
    (atX Q h S u x) (center Q h S u)) (fun _ => local_nn _ _ _) (fun _ => sqF_nn _)

#print axioms budget_cap
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

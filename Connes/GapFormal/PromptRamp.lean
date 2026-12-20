import Connes.GapFormal.PromptMove
import Connes.GapFormal.PromptScalar

/-! costenergy.tex eq:varD. Average change along all scales after
taking the square root of the between-point variance. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Prompt
open Block
open Ramp
variable [DecidableEq ι] (S : Scan F ι) {H : Op ι} (a : 0 ≤ H) (Q : Grid)

/-- Array of pinched cutoffs on incident point and line pairs (eq:varD). -/
def readings (u : ℝ) (x : Point F) (w : Line F) := test a (S.P x w) u

variable (l : S.lines = through c)
include l

/-- The variation of the point means is the between-point variance (eq:varD). -/
lemma change_eq (u : ℝ) : change c (readings S a u) = betweenPt S a u := by
  simp only [betweenPt,Ramp.atPoint,bary,l]
  rfl

/-- The conditional point loss is the within-point variance (eq:varD). -/
lemma points_eq (u : ℝ) : pointLoss c (readings S a u) = withinPt S a u := by
  simp only [withinPt,l]
  rfl

variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Integrate the incidence comparison over the common scale rule (eq:varD). -/
lemma overall :
    √(Q.normInt (betweenPt S a)) ≤
      √(Q.normInt (fun u => lineLoss c (readings S a u))) +
      √(W.s₀ * (Q.normInt (betweenPt S a) + Q.normInt (withinPt S a))) := by
  have g := Q.lift (fun u => motion c (readings S a u) q)
    (fun _ => lines_nn _ _) (fun _ => mul_nonneg (by norm_num [W.s₀])
      (add_nonneg (change_nn _ _) (points_nn _ _)))
  simpa only [change_eq c S a l,points_eq c S a l,Grid.norm_mul,Grid.norm_add] using g

variable (paid : ∀ {H : Op ι} (a : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S a) →
  Q.normInt (fun u => lineLoss c (readings S a u)) ≤ Grove.h * energy S H)
include paid

/-- Deduce the point movement estimate from control of variation along lines (eq:varD). -/
theorem from_line : Motion S := by
  intro H a Q k
  apply absorb (Q.norm_nn (Block.between_nn S a)) (Block.D_pos S a)
  exact (overall c S a Q l q).trans
    (add_le_add (sqrt_le_sqrt (paid a Q k)) (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (within_cap S a k))
        (by norm_num [W.s₀]))))

#print axioms from_line
end Prompt
end Grove
end MIPStar.GapFormal.ScalePrice

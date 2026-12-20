import Connes.GapFormal.HarmonicStatistics

/-! costblock.tex eq:blockloss, splitting around the global mean. -/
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


open Real

/-- Apply the root mean square triangle inequality to weighted quadrature (eq:blockloss). -/
lemma lift_avg {f g r : ℝ → ℝ} (l : ∀ u, √(r u) ≤ √(f u)+√(g u))
    (p : ∀ u, 0 ≤ f u) (q : ∀ u, 0 ≤ g u) :
    √(Q.avg r) ≤ √(Q.avg f) + √(Q.avg g) := by
  apply sum_triangle (fun j => mul_nonneg (Q.pos j) (p (Q.node j)))
    (fun j => mul_nonneg (Q.pos j) (q (Q.node j)))
  intro j
  rw [sqrt_mul (Q.pos j),sqrt_mul (Q.pos j),← mul_add,mul_pow,sq_sqrt (Q.pos j)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mp (l _)).2 (Q.pos j)

/-- Control integrated loss at the overall mean using the between-point variation (eq:blockloss). -/
theorem move_cap :
    √(Q.avg (budget Q h S)) ≤ √(Q.avg (selfCost Q h S)) + √(Q.avg (variety Q h S)) :=
  lift_avg Q (budget_cap Q h S) (self_nn' Q h S) (variety_nn Q h S)

/-- Split the mean prompt loss at a fixed parameter into three costs (eq:blockloss). -/
lemma cost_point (u : ℝ) :
    Flow.readings S (fun P => loss S (sample Q h P u)) ≤
      intra Q h S u + variety Q h S u + budget Q h S u := by
  have e := (Pts).mono fun x => loss_mix S (S.lines x) (fun l => sample Q h (S.P x l) u)
    (fun l => (sample_pos Q h _ u).posSemidef.isHermitian.eq)
  rw [Draw.add] at e
  rw [add_assoc]
  exact e.trans (add_le_add le_rfl (loss_mix S (Pts) (atX Q h S u)
    (fun x => (bary_nn Q h (S.lines x) (S.P x) u).posSemidef.isHermitian.eq)))

/-- Bound total integrated loss by the two variances and loss at the overall mean (eq:blockloss). -/
theorem cost_bound :
    average Q h S ≤ Q.avg (intra Q h S) + Q.avg (variety Q h S) + Q.avg (budget Q h S) := by
  have e := Grid.mono Q.toGrid (cost_point Q h S)
  simp only [Flow.readings,Grid.add,Grid.draw] at e
  exact e

#print axioms move_cap
#print axioms cost_bound
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

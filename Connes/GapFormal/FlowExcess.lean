import Connes.GapFormal.FlowPass

/-! The spectral part of the cost of passing one in costreuse.tex. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

open BridgeLift

/-- Positive part of the amount above one (sec:reuse). -/
def excess (s : ℝ) := max (s-1) 0

/-- Indicator of the spectral region strictly above one (sec:reuse). -/
def above (s : ℝ) : ℝ := if 1 < s then 1 else 0

/-- The positive excess gives a positive operator (sec:reuse). -/
lemma excess_pos (a : 0 ≤ T) : 0 ≤ fc a excess := by
  rw [← map_zero (fc a)]
  exact fc_le a fun i => le_max_right _ _

/-- The excess times the complement equals minus its square (sec:reuse). -/
lemma excess_eq (a : 0 ≤ T) :
    fc a excess * (1-T) = -(fc a excess*fc a excess) := by
  have e : excess * (1-id : ℝ → ℝ) = -(excess*excess) := by
    funext s
    change max (s-1) 0 * (1-s) = -(max (s-1) 0*max (s-1) 0)
    rw [show 1-s = -(s-1) by ring]
    rcases le_total (s-1) 0 with h|h
    · simp [max_eq_right h]
    · rw [max_eq_left h,mul_neg]
  simpa only [map_mul,map_neg,map_sub,map_one,fc_id] using congrArg (fc a) e

/-- The region above one defines an orthogonal projection (sec:reuse). -/
lemma above_orth (a : 0 ≤ T) : Orth (fc a above) := by
  refine ⟨fc_herm _ _,?_⟩
  rw [← map_mul]
  apply congrArg
  funext s
  simp only [Pi.mul_apply,above]
  split <;> norm_num

/-- The projection above one supports the entire excess (sec:reuse). -/
lemma excess_support (a : 0 ≤ T) : fc a excess * fc a above = fc a excess := by
  rw [← map_mul]
  apply congrArg
  funext s
  simp only [Pi.mul_apply,above,excess]
  split
  · exact mul_one _
  · next h => simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- The positive operator dominates its projection above one (sec:reuse). -/
lemma above_le (a : 0 ≤ T) : fc a above ≤ T := by
  refine le_trans ?_ (fc_id a).le
  apply fc_le
  intro i
  change above (eig a i) ≤ eig a i
  unfold above
  split
  · next h => exact h.le
  · exact eig_nonneg a i

include k in
/-- Apply the discrepancy estimate to the actual spectral excess (sec:reuse). -/
theorem Choice.excess_bound (a : 0 ≤ T) (g : 0 < u₀) :
    tr (fc a excess * fc a excess * (B*B)) ≤ lam^2*tr (T*gamma S B V) :=
  k.pass a g (excess_pos a) (excess_eq a) (above_orth a) (excess_support a) (above_le a)

#print axioms Choice.excess_bound
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.FlowPrice

/-! costreuse.tex eq:returnflow. Local cubic charge with the positive-part correction. -/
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

open Penalty

/-- Offset cubic in the penalty eigenvalue s (eq:returnflow). -/
def cubic (s : ℝ) := baseFee + z*(1-s)^2/2 + (1-z)*((1-s)^3/3-excess s^3/(6*lam))

/-- Negative derivative of the offset cubic (eq:returnflow). -/
def toll (s : ℝ) := z*(1-s) + (1-z)*((1-s)^2+excess s^2/(2*lam))

/-- Positive part of the cubic reward (eq:returnflow). -/
def clipped (s : ℝ) := max (cubic s) 0
/-- Retain the derivative charge only where the cubic is nonnegative (eq:returnflow). -/
def demand (s : ℝ) := if 0 ≤ cubic s then toll s else 0

/-- Express the spectral derivative charge using the squared excess (eq:returnflow). -/
lemma toll_eq (a : 0 ≤ T) :
    fc a toll = z • (1-T) + (1-z) •
      ((1-T)*(1-T) + (1/(2*lam)) • (fc a excess * fc a excess)) := by
  have e : toll = z • (1-id : ℝ → ℝ) + (1-z) •
      ((1-id)*(1-id) + (1/(2*lam)) • (excess*excess)) := by
    funext s
    simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,Pi.one_apply,
      smul_eq_mul,id_eq,toll]
    ring
  rw [e,map_add,map_smul,map_smul,map_add,map_mul,map_smul,map_mul,map_sub,map_one,fc_id]

include k in
/-- Test the optimizer equation with the cubic weight (eq:returnflow). -/
lemma Choice.cubic_pair (a : 0 ≤ T) (g : 0 < u₀) :
    tr ((1-T)*(1-T)*(B*B)) + tr (fc a excess * fc a excess * (B*B))/(2*lam) ≤
      tr ((1-T)*(B*B)) - lam/2*tr (T*(B*B - D S (B*B))) := by
  have e := k.pair a g a
  rw [Matrix.sub_mul 1 T (1-T),Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc T,tr_sub]
  have c := k.excess_bound a g
  have p := mul_nonneg g.le (positive_pair a k.pos)
  norm_num [lam] at e c p ⊢
  linarith only [e,c,p]

include k in
/-- Bound the local cubic charge including the cost above one (eq:returnflow). -/
theorem Choice.cubic (a : 0 ≤ T) (g : 0 < u₀) :
    tr (fc a toll * (B*B)) ≤ tr ((1-T)*(B*B)) -
      (1-z)*lam/2*tr (T*(B*B-D S (B*B))) := by
  simp only [toll_eq,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  have e := k.cubic_pair a g
  norm_num [lam,z] at e ⊢
  linarith only [e]

#print axioms Choice.cubic
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

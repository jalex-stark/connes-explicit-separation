import Connes.GapFormal.FlowRise

/-! costflow.tex. A profitable insertion points strictly into the
trace-square domain and has strictly positive perturbed first variation. -/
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


/-- Choose a positive step small enough for two simultaneous inequalities (sec:flow). -/
lemma small_two {x y : ℝ} (a : 0 < x) (b : 0 < y) (r s : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t*r < x ∧ t*s < y := by
  have c : 0 < 1+|r| := by positivity
  have d : 0 < 1+|s| := by positivity
  obtain ⟨t,p,q⟩ := exists_between (lt_min (div_pos a c) (div_pos b d))
  obtain ⟨g,h⟩ := lt_min_iff.mp q
  refine ⟨t,p,lt_of_le_of_lt ?_ ((lt_div_iff₀ c).mp g),
    lt_of_le_of_lt ?_ ((lt_div_iff₀ d).mp h)⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self r]) p.le
  · exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self s]) p.le

namespace Choice
include k

/-- A positive payoff gives a direction into the feasible domain (sec:flow). -/
lemma inward (g : 0 < u₀) : 0 < tr ((1-T)*(B*B)) := by
  rw [payoff,k.star] at g
  exact lt_of_le_of_lt (mul_nonneg lam_pos.le (effort_nn S B V)) (sub_pos.mp g)

/-- The squared maximizing input has positive trace at positive payoff (sec:flow). -/
lemma mass_sq (g : 0 < u₀) : 0 < tr (B*B) := by
  refine (positive (square_pos k.star)).lt_of_ne ?_
  intro h
  have w := zero_mass (square_pos k.star) h.symm
  have e := k.inward g
  rw [w,Matrix.mul_zero] at e
  simp [tr] at e

/-- The sufficient local inequality makes the insertion rate nonnegative (sec:flow). -/
lemma rate_nn {P : Op ι} (j : Sufficient S P) (a : 0 ≤ T) (g : 0 < u₀) :
    0 ≤ rate S P a (B*B) := by
  have b := bound_left (fc_le a (f := demand) (g := toll) (fun _ => demand_le _))
    (square_pos k.star)
  have h := j a k g
  have c := k.cubic a g
  unfold rate energyPair ce
  unfold energyPair at h
  norm_num [θ,z,mult,lam] at h c ⊢
  linarith only [b,h,c]

#print axioms rate_nn
#print axioms mass_sq
end Choice
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.FlowMargin

/-! costflow.tex eq:stopflow. At a perturbed maximum there can be
no positive insertion, provided the two point tests pay their local price. -/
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

variable {P : Op ι} {η : ℝ}

/-- A sufficiently small inward insertion stays in the domain (eq:stopflow). -/
lemma enter {Y : Op ι} (d : T ∈ domain ι) (b : 0 ≤ Y)
    {s : ℝ} (p : 0 < s) (h : s*sqF Y < 2*tr ((1-T)*Y)) :
    T+s • Y ∈ domain ι := by
  refine ⟨add_nonneg d.1 (smul_nonneg p.le b),?_⟩
  rw [sq_shift,tr_add,tr_smul,dot,b.posSemidef.isHermitian.eq,rotate Y T]
  rw [Matrix.sub_mul,Matrix.one_mul,tr_sub] at h
  linarith only [d.2,mul_lt_mul_of_pos_left h p]

include k in
/-- A profitable insertion strictly increases the perturbed objective (eq:stopflow). -/
theorem Choice.strict (p : 0 ≤ P) (j : Sufficient S P) (d : T ∈ domain ι)
    (g : 0 < u₀) (h : 0 < η) :
    ∃ U ∈ domain ι, objective S P η T < objective S P η U := by
  obtain ⟨s,e,m,n⟩ := small_two (mul_pos (by norm_num : (0:ℝ)<2) (k.inward g))
    (mul_pos h (k.mass_sq g)) (sqF (B*B)) (remainderCost S P (B*B))
  have c := square_pos k.star
  have f := enter d c e m
  refine ⟨_,f,?_⟩
  have w := potential_shift S P T (B*B) p d c s f
  rw [objective,objective,tr_add,tr_smul]
  linarith only [w,mul_nonneg e.le (k.rate_nn j d.1 g),mul_lt_mul_of_pos_left n e]

/-- Stopping tests at every positive matrix and feasible common action (eq:stopflow). -/
def Stopped (S : Scan F ι) (T : Op ι) : Prop :=
  ∀ {Y : Op ι}, 0 ≤ Y → ∀ {W : Action F ι}, Valid W →
    tr ((1-T)*(Y*Y)) ≤ lam*effort S Y W

/-- Every maximizer satisfies the stopping inequality (eq:stopflow). -/
theorem stop (p : 0 ≤ P) (j : Sufficient S P) (d : T ∈ domain ι) (h : 0 < η)
    (m : IsMaxOn (objective S P η) (domain ι) T) : Stopped S T := by
  obtain ⟨B,V,r⟩ := choose S T
  have e : payoff S T B V ≤ 0 := by
    by_contra! g
    obtain ⟨U,u,w⟩ := r.strict p j d g h
    exact w.not_ge (m u)
  intro Y y W w
  have f := (r.test y w).trans (mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg _))
  rwa [payoff,y.posSemidef.isHermitian.eq,sub_nonpos] at f

#print axioms Choice.strict
#print axioms stop
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

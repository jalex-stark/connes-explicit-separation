import Connes.GapFormal.RawRise

/-! costflow.tex eq:stopflow for the first-game payment. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

variable {P : Op ι} {η : ℝ}

include k in
/-- The raw local inequality gives nonnegative insertion rate (eq:stopflow). -/
lemma billRate_nn {P : Op ι} (j : billSufficient S P) (a : 0 ≤ T) (g : 0 < u₀) :
    0 ≤ billRate S P a (B*B) := by
  have b := bound_left (fc_le a (f := demand) (g := toll) (fun _ => demand_le _))
    (square_pos k.star)
  have h := j a k g
  have c := k.cubic a g
  unfold billRate energyPair billCE
  unfold energyPair at h
  norm_num [θ,z,big,lam] at h c ⊢
  linarith only [b,h,c]

include k in
/-- A positive insertion strictly improves the raw perturbed objective (eq:stopflow). -/
theorem billStrict (p : 0 ≤ P) (j : billSufficient S P) (d : T ∈ domain ι)
    (g : 0 < u₀) (h : 0 < η) :
    ∃ U ∈ domain ι, billObjective S P η T < billObjective S P η U := by
  obtain ⟨s,e,m,n⟩ := small_two (mul_pos (by norm_num : (0:ℝ)<2) (k.inward g))
    (mul_pos h (k.mass_sq g)) (sqF (B*B)) (billRemainderCost S P (B*B))
  have c := square_pos k.star
  have f := enter d c e m
  refine ⟨_,f,?_⟩
  have w := billPotential_shift S P T (B*B) p d c s f
  rw [billObjective,billObjective,tr_add,tr_smul]
  linarith only [w,mul_nonneg e.le (billRate_nn k j d.1 g),mul_lt_mul_of_pos_left n e]
/-- A maximizer of the raw objective must satisfy the stopping condition (eq:stopflow). -/
theorem billStop (p : 0 ≤ P) (j : billSufficient S P) (d : T ∈ domain ι) (h : 0 < η)
    (m : IsMaxOn (billObjective S P η) (domain ι) T) : Stopped S T := by
  obtain ⟨B,V,r⟩ := choose S T
  have e : payoff S T B V ≤ 0 := by
    by_contra! g
    obtain ⟨U,u,w⟩ := billStrict r p j d g h
    exact w.not_ge (m u)
  intro Y y W w
  have f := (r.test y w).trans (mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg _))
  rwa [payoff,y.posSemidef.isHermitian.eq,sub_nonpos] at f

#print axioms billStrict
#print axioms billStop

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.TraceVariation

/-! Dinur/paper/costdecode.tex sec:label. Explicit optimal dual
certificate and trace equality, without a duality hypothesis. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open scoped Classical
namespace Optimize
open HS Channel
variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable (D : A → Op ι) (T : POVM A ι) (u : ι → ℂ) (i : A) (t : ℝ)

/-- The trace of the dual operator equals the primal reward (sec:label). -/
lemma exact_score : tr (dual D T) = objective D T.E := by
  rw [dual,tr_smul,tr_sum,Finset.mul_sum,objective]
  refine sum_congr rfl fun a _ => ?_
  rw [tr_add,rotate (D a)]; ring

variable (ha : ∀ a, 0 ≤ D a)
include ha

/-- The symmetrized dual operator is Hermitian (sec:label). -/
lemma self_dual : (dual D T)ᴴ = dual D T := by
  rw [dual,conjTranspose_smul,star_trivial,conjTranspose_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,
    (T.posSemidef a).isHermitian.eq,(ha a).posSemidef.isHermitian.eq,add_comm]

/-- Optimality under rank one perturbations gives dual feasibility (sec:label). -/
theorem dual_bound (opt : Best D T) : D i ≤ dual D T := by
  refine form_le (ha i).posSemidef.isHermitian.eq (self_dual D T ha) fun x => ?_
  rw [← ray_trace,← ray_trace]
  suffices p : 2*tr (ray x*D i) ≤ 2*tr (ray x*dual D T) by linarith
  apply small_change (N₂ x) _ _ (sq_nonnegative x) (positive_pair (ray_nn x) (ha i))
  intro r hr hu
  have e := (comparison D T x i r ha).trans (opt _ (feasible T x i r hr hu))
  unfold amount at e
  linarith

/-- The trace slack vanishes separately at every outcome (sec:label). -/
theorem slack_score (opt : Best D T) : tr (T.E i*(dual D T-D i)) = 0 := by
  have g : ∑ a, tr (T.E a*(dual D T-D a)) = 0 := by
    simp only [Matrix.mul_sub,tr_sub,sum_sub_distrib]
    rw [← tr_sum,← Matrix.sum_mul,T.sum_eq_one,Matrix.one_mul,exact_score]
    exact sub_self _
  exact (sum_eq_zero_iff_of_nonneg (fun a _ => positive_pair
    (T.posSemidef a).nonneg (sub_nonneg.mpr (dual_bound D T a ha opt)))).mp g i (mem_univ _)

#print axioms exact_score
#print axioms dual_bound
#print axioms slack_score
end Optimize
end MIPStar.GapFormal.ScalePrice

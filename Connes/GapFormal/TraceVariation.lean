import Connes.GapFormal.RankVariation

/-! Dinur/paper/costdecode.tex, trace optimization. The symmetrized
first variation of the objective bounds every score operator. -/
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

/-- Symmetrized operator representing the first variation (sec:label). -/
def dual := (1/2:ℝ) • ∑ a, (T.E a*D a + D a*T.E a)

/-- Expand compression of a single outcome to second order (sec:label). -/
lemma expand (X : Op ι) :
    compress u t * X * compress u t =
    X - t • (ray u * X + X * ray u) + t^2 • (ray u * X * ray u) := by
  simp only [compress,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul]
  module

/-- Compare the linearized reward of one outcome with its compressed reward (sec:label). -/
lemma marginal (a : A) (ha : 0 ≤ D a) :
    tr (T.E a*D a) - t * tr (ray u*(T.E a*D a+D a*T.E a)) ≤
    tr (compress u t*T.E a*compress u t*D a) := by
  rw [expand,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    tr_add,tr_sub,tr_smul,tr_smul,Matrix.mul_add,tr_add,
    Matrix.add_mul,tr_add,Matrix.mul_assoc,cycle (T.E a) (ray u),cycle,
    ← Matrix.mul_assoc (ray u),← Matrix.mul_assoc (ray u) (D a)]
  have p := positive_pair
    (self_nn (T.posSemidef a).nonneg (ray_nn u).posSemidef.isHermitian.eq) ha
  linarith only [mul_nonneg (sq_nonneg t) p]

/-- Bound the first variation using the full perturbed objective (sec:label). -/
theorem comparison (ha : ∀ a, 0 ≤ D a) :
    objective D T.E - t*(2*tr (ray u*dual D T)) +
      amount u t * tr (ray u*D i) ≤ objective D (variant T u i t) := by
  have h := sum_le_sum (s:=univ) (fun a _ => marginal D T u t a (ha a))
  rw [sum_sub_distrib,← Finset.mul_sum,
    ← tr_sum _ (fun a => ray u*(T.E a*D a + D a*T.E a)),← Matrix.mul_sum] at h
  have b : 2*tr (ray u*dual D T) = tr (ray u*∑ a, (T.E a*D a + D a*T.E a)) := by
    rw [dual,Matrix.mul_smul,tr_smul]; ring
  rw [b,objective,objective]
  conv_rhs => simp only [variant,Matrix.add_mul,tr_add,sum_add_distrib]
  refine add_le_add h (le_of_eq ?_)
  rw [sum_eq_single i]
  · rw [if_pos rfl,Matrix.smul_mul,tr_smul]
  · intro j _ e; simp [e,tr]
  · simp

#print axioms marginal
#print axioms comparison
end Optimize
end MIPStar.GapFormal.ScalePrice

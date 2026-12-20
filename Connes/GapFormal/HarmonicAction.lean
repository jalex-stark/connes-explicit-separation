import Connes.GapFormal.HarmonicImage

/-! costflow.tex. Subunitality at zero eigenvalues and the cross-entry formula. -/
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


/-- The diagonal overlap is at most one including the zero coordinate (sec:flow). -/
lemma coeff_diag (x : ℝ) : coeff x x ≤ 1 := by
  by_cases h : x = 0
  · norm_num [coeff,h]
  rw [coeff,div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

/-- Clear the denominator in the harmonic coefficient (sec:flow). -/
lemma coeff_eq (x y : ℝ) : (x^2+y^2)*coeff x y = 2*x*y := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with a|a
  · have q : x = 0 := by nlinarith only [a,sq_nonneg y]
    rw [q]; simp [coeff]
  exact mul_div_cancel₀ _ a.ne'

/-- The feature reduction sends identity below itself (sec:flow). -/
lemma reduce_one (k : Exact Q (eig a)) : reduce a Q 1 ≤ 1 := by
  simp only [reduce,Matrix.mul_one,filterOp,← map_mul,← map_smul,← map_sum]
  rw [← map_one (act a)]
  apply act_mono
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.one_apply]
  exact (k i i).le.trans (coeff_diag _)

/-- Reducing the point measurement gives a feasible auxiliary action (sec:flow). -/
lemma valid (S : Scan F ι) (k : Exact Q (eig a)) :
    Flow.Valid (fun x i => reduce a Q ((S.M x).E i)) := by
  refine ⟨fun x i => reduce_pos a Q (mean_pos S x i),fun x => ?_⟩
  rw [reduce_sum,(S.M x).sum_eq_one]
  exact reduce_one a Q k

/-- In the eigenbasis reduction multiplies each block by its harmonic overlap (sec:flow). -/
lemma reduce_tile (k : Exact Q (eig a)) (M : Op ι) (i j : ι) :
    tile a a (reduce a Q M) i j = coeff (eig a i) (eig a j) • tile a a M i j := by
  rw [← k i j]
  unfold Block.tile reduce
  simp only [Grid.avg,Finset.sum_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul]
  apply sum_congr rfl
  intro r _
  rw [filterOp,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_act,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (act a _),act_mul,
    Matrix.mul_smul,← smul_smul,← smul_smul]

#print axioms valid
#print axioms reduce_tile
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

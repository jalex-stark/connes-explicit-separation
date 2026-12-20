import Connes.GapFormal.BlockWeights

/-! costramp.tex, eq:rampdist. Spectral comparison for any rectangular block between two cutoffs. -/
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

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable (T : Op ι) (i j : ι)

omit [DecidableEq ι] in
/-- Real scaling multiplies the squared Frobenius norm by the squared factor (eq:rampdist). -/
lemma sq_scale (c : ℝ) : sqF (c • T) = c^2 * sqF T := by
  rw [sqF,dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    tr_smul,tr_smul,sqF,dot]
  ring

/-- Evaluate the cutoff difference in each spectral block (eq:rampdist). -/
lemma tile_diff (u : ℝ) : tile a b (J a u*T-T*J b u) i j =
    (cut (eig a i) u - cut (eig b j) u) • tile a b T i j := by
  rw [tile_sub]
  unfold tile Ramp.J
  rw [← Matrix.mul_assoc,mul_act,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc _ T,
    Matrix.mul_assoc _ (act b _) ((basis b).E j),act_mul,Matrix.mul_smul,sub_smul]

/-- Sum the integrated scalar distances against squared block norms (eq:rampdist). -/
lemma integrated (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) =
    ∑ i, ∑ j, distance (eig a i) (eig b j) * sqF (tile a b T i j) := by
  simp_rw [← resolve a b (J a _*T-T*J b _),tile_diff,sq_scale,
    Grid.norm_sum,Grid.norm_mul',scalar a b k]

/-- Use the scalar Lipschitz estimate in one block (eq:rampdist). -/
lemma tile_lip : distance (eig a i) (eig b j) * sqF (tile a b T i j) ≤
    sqF (tile a b (X*T-T*Y) i j) := by
  rw [tile_comm,sq_scale]
  exact mul_le_mul_of_nonneg_right (lip (eig_nonneg a i) (eig_nonneg b j)) (sqF_nn _)

/-- Bound the integrated intertwining error by its original squared norm (eq:rampdist). -/
theorem contraction (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤ sqF (X*T-T*Y) := by
  rw [integrated a b T k,← resolve a b (X*T-T*Y)]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => tile_lip a b T i j

/-- Specialize to the identity block for a matrix difference estimate (eq:rampdist). -/
theorem lipschitz (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u - J b u)) ≤ sqF (X-Y) := by
  simpa only [Matrix.mul_one,Matrix.one_mul] using contraction a b 1 k

#print axioms integrated
#print axioms lipschitz
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

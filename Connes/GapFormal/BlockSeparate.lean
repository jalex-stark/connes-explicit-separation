import Connes.GapFormal.BlockCompare

/-! costramp.tex eq:rampdist, the contribution from different labels. -/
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

/-- Evaluate the squared block norm after multiplying on the left (eq:rampdist). -/
lemma tile_l : sqF (tile a b (X*T) i j) = (eig a i)^2*sqF (tile a b T i j) := by
  unfold tile
  rw [← Matrix.mul_assoc,mul_eig,Matrix.smul_mul,Matrix.smul_mul,sq_scale]

/-- Evaluate the squared block norm after multiplying on the right (eq:rampdist). -/
lemma tile_r : sqF (tile a b (T*Y) i j) = (eig b j)^2*sqF (tile a b T i j) := by
  unfold tile
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Y,eig_mul,Matrix.mul_smul,sq_scale]

/-- Bound the integrated error of different labels by the two separate costs (eq:rampdist). -/
theorem different (k : Paired a b Q) :
    Q.normInt (fun u => sqF (J a u*T-T*J b u)) ≤ (sqF (X*T) + sqF (T*Y))/t := by
  rw [integrated a b T k,← resolve a b (X*T),← resolve a b (T*Y)]
  simp only [← sum_add_distrib,Finset.sum_div,tile_l,tile_r]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← add_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (separate (eig_nonneg a i) (eig_nonneg b j)) (sqF_nn _)

#print axioms different
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.HarmonicAction

/-! costflow.tex eq:rightenergy. Solve the Sylvester equation on
all pairs of eigenspaces, including the double zero eigenspace. -/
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


/-- A left input factor acts by its block eigenvalue (eq:rightenergy). -/
lemma tile_left (U : Op ι) (i j : ι) :
    tile a b (X*U) i j = eig a i • tile a b U i j := by
  rw [Block.tile,← Matrix.mul_assoc,mul_eig,Matrix.smul_mul,Matrix.smul_mul,Block.tile]

/-- A right input factor acts by its block eigenvalue (eq:rightenergy). -/
lemma tile_right (U : Op ι) (i j : ι) :
    tile a b (U*Y) i j = eig b j • tile a b U i j := by
  rw [Block.tile,← Matrix.mul_assoc,Matrix.mul_assoc _ Y,eig_mul,Matrix.mul_smul,Block.tile]

/-- A matrix is determined by its spectral blocks (eq:rightenergy). -/
lemma tile_ext {M N : Op ι} (g : ∀ i j, tile a b M i j = tile a b N i j) : M = N := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  rw [← Block.resolve a b]
  simp [tile_sub,g,sqF,dot,tr]

/-- The common positive action solves the Sylvester equation also on the kernel (eq:rightenergy). -/
lemma sylvester (k : Exact Q (eig a)) (M : Op ι) :
    X*(X*reduce a Q M) + reduce a Q M*X*X = (2:ℝ) • (X*M*X) := by
  apply tile_ext a a
  intro i j
  have l (A B : Op ι) : tile a a (A+B) i j = tile a a A i j + tile a a B i j :=
    by simp only [Block.tile,Matrix.mul_add,Matrix.add_mul]
  have r (U : Op ι) : tile a a ((2:ℝ) • U) i j = (2:ℝ) • tile a a U i j :=
    by simp only [Block.tile,Matrix.mul_smul,Matrix.smul_mul]
  rw [l,r,tile_left,tile_left,tile_right,tile_right,tile_right,tile_left,reduce_tile a Q k]
  simp only [smul_smul,← add_smul]
  exact congrArg (fun t : ℝ => t • tile a a M i j) (by
    linarith only [coeff_eq (eig a i) (eig a j)])

#print axioms sylvester
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

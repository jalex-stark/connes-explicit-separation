import Connes.GapFormal.BlockEigenspace

/-! costramp.tex eq:bessel, entry calculations using spectral projections. -/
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

variable (T : Op ι) (i j : ι)

/-- Matrix block between two indexed eigenprojections (eq:bessel). -/
def tile (i j : ι) := (basis a).E i * T * (basis b).E j

/-- The squared norms of the spectral blocks sum to the full squared norm (eq:bessel). -/
lemma resolve : (∑ i, ∑ j, sqF (tile a b T i j)) = sqF T := by
  simp only [tile,resolve_r,resolve_l]

/-- Express a single block norm by a trace (eq:bessel). -/
lemma tile_tr : sqF (tile a b T i j) =
    tr (Tᴴ * (basis a).E i * T * (basis b).E j) := by
  rw [tile,square_right (orth _ _),conjTranspose_mul,(orth (basis a) _).star,
    ← Matrix.mul_assoc,rotate _ ((basis a).E i)]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,(basis a).proj]
  rw [rotate _ Tᴴ]
  simp only [Matrix.mul_assoc]

/-- Compute a doubly weighted sum of block norms as a trace (eq:bessel). -/
lemma weighted (f g : ι → ℝ) :
    (∑ i, ∑ j, f i*g j*sqF (tile a b T i j)) =
      tr (Tᴴ*act a f*T*act b g) := by
  rw [← decompose a f,← decompose b g]
  simp only [Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,tr_sum,
    tr_smul,tile_tr,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Spectral blocks preserve differences (eq:bessel). -/
lemma tile_sub (U : Op ι) : tile a b (T-U) i j =
    tile a b T i j - tile a b U i j := by simp only [tile,Matrix.mul_sub,Matrix.sub_mul]

/-- An intertwining difference multiplies each block by an eigenvalue difference (eq:bessel). -/
lemma tile_comm : tile a b (X*T-T*Y) i j =
    (eig a i - eig b j) • tile a b T i j := by
  rw [tile_sub]
  unfold tile
  rw [← Matrix.mul_assoc,mul_eig,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc _ T Y,
    Matrix.mul_assoc _ Y,eig_mul,Matrix.mul_smul,sub_smul]

#print axioms weighted
#print axioms tile_comm
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

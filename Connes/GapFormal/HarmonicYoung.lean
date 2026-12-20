import Connes.GapFormal.HarmonicSecond

/-! costweighted.tex eq:deduct. Price the cross term in both signs. -/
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

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)


/-- Signed cross term of the two leakage blocks (eq:deduct). -/
def interaction (H E D : Op ι) := -2*dot (leak H D E)ᴴ (leak H E D)
/-- Trace pairing with the projector difference on both sides (eq:deduct). -/
def offset (H E D : Op ι) := tr (H*(E-D)*H*(E-D))
/-- Combined inverse trace weight of the two leakage blocks (eq:deduct). -/
def burden (H E D : Op ι) := Block.fee a Y (leak H E D) + Block.fee b X (leak H D E)

include h e d b in
/-- Compare one inverse weight with a discarded block pairing (eq:deduct). -/
lemma regional (k : E*X = E*H*E) (l : X*E = E*H*E) (z : Y*D = D*H*D) :
    Block.fee a Y (leak H E D) ≤ dot (Block.front H D E)ᴴ (rest H E D) := by
  have g := bound_left (block_schur a h e k (k.trans l.symm) ((1-E)*D)) b
  rw [fee_dot e d z] at g
  exact g

include h e d b in
/-- Charge a weighted inverse term to the two discarded costs (eq:deduct). -/
lemma local_young (k : E*X = E*H*E) (l : X*E = E*H*E) (z : Y*D = D*H*D)
    (r : ℝ) (w : 0 ≤ r) :
    2*r*Block.fee a Y (leak H E D) ≤ r^2*sqF (Block.front H D E) + sqF (rest H E D) := by
  have g := mul_le_mul_of_nonneg_left (regional a b h e d k l z)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) w)
  have t := sqF_nn (r • (Block.front H D E)ᴴ - (1:ℝ) • rest H E D)
  rw [diff,Block.sq_scale,Block.sq_scale,dot_scale,adj] at t
  linarith only [t,g]

include h e d in
/-- Keep both signs of the leakage cross term in the matching comparison (eq:deduct). -/
lemma both_cross :
    sqF (matchOp H E D) + 2*(-interaction H E D) ≤ sqF (leak H E D) +
      sqF (leak H D E) + sqF (rear H D E) + sqF (rear H E D) := by
  have g := sqF_nn ((rear H E D)ᴴ - rear H D E)
  rw [diff,adj] at g
  rw [match_difference e d h.posSemidef.isHermitian.eq,diff,adj,interaction,
    Block.cross e d h.posSemidef.isHermitian.eq]
  linarith only [g]

#print axioms local_young
#print axioms both_cross
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

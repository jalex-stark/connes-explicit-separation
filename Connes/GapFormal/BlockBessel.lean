import Connes.GapFormal.BlockCross
import Connes.GapFormal.BlockSchur

/-! costramp.tex eq:bessel. Pair the Schur inequality with the other
pinched operator, then use Young's inequality with the final blend. -/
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

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

include e d in
/-- Identify the trace cost as the pairing of two discarded blocks (eq:bessel). -/
lemma fee_dot (k : Y*D = D*H*D) :
    tr (((1-E)*D)ᴴ * H * ((1-E)*D) * Y) =
    dot (front H D E)ᴴ (rest H E D) := by
  rw [dot,conjTranspose_conjTranspose,rotate _ Y,conjTranspose_mul,d.star,
    (orth_complement e).star]
  unfold front rest
  simp only [← Matrix.mul_assoc]
  rw [k,Matrix.mul_assoc _ (1-E) (1-E),(orth_complement e).sq]

omit [DecidableEq ι] in
/-- Use the chosen mixture weights to pay for the block cross term (eq:bessel). -/
lemma young (T U : Op ι) :
    2*(1-blend)*dot Tᴴ U ≤ (blend-1/t)*sqF T + blend*sqF U := by
  have p := sqF_nn ((69:ℝ) • Tᴴ - (74:ℝ) • U)
  rw [diff,sq_scale,sq_scale,adj,dot_scale] at p
  unfold blend t
  linarith only [p]

include h e d b in
/-- Bound the inverse trace weight by the discarded block costs (eq:bessel). -/
theorem bessel (k : E*X = E*H*E) (l : X*E = E*H*E) (z : Y*D = D*H*D) :
    2*(1-blend)*fee a Y (leak H E D) ≤
      (blend-1/t)*sqF (front H D E) + blend*sqF (rest H E D) := by
  have g := bound_left (block_schur a h e k (k.trans l.symm) ((1-E)*D)) b
  rw [fee_dot e d z] at g
  exact (mul_le_mul_of_nonneg_left g (show 0 ≤ 2*(1-blend) by norm_num [blend])).trans
    (young _ _)

#print axioms bessel
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

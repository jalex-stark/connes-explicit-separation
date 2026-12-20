import Connes.GapFormal.BlockSplit

/-! costramp.tex eq:bessel. The cross term is a product of the two
unused blocks, by cyclicity. -/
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

variable (r : Hᴴ = H)
include e d r

/-- Compute the adjoint of the opposite leakage block (eq:bessel). -/
lemma leak_star : (leak H D E)ᴴ = E*(1-D)*H*D := by
  simp only [leak,conjTranspose_mul,d.star,e.star,(orth_complement d).star,r,Matrix.mul_assoc]

/-- Express the matching difference by the two leakage blocks (eq:bessel). -/
lemma match_difference : matchOp H E D = (leak H D E)ᴴ - leak H E D := by
  rw [leak_star e d r]
  simp only [matchOp,leak,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_assoc]
  abel

/-- Exchanging the projectors negates the adjoint of the matching difference (eq:bessel). -/
lemma transpose_match : (matchOp H E D)ᴴ = -matchOp H D E := by
  rw [match_difference e d r,match_difference d e r,conjTranspose_sub,
    conjTranspose_conjTranspose,neg_sub]

omit e d r [DecidableEq ι] in
/-- Remove one copy of a projector under the trace (eq:bessel). -/
lemma compress_tr (P T : Op ι) (h : Orth P) : tr (P*T*P) = tr (T*P) := by
  rw [Matrix.mul_assoc,rotate P,Matrix.mul_assoc,h.sq]

/-- Transfer the leakage cross term to the complementary row blocks (eq:bessel). -/
lemma cross :
    dot ((leak H D E)ᴴ) (leak H E D) = dot ((rear H E D)ᴴ) (rear H D E) := by
  rw [dot_sym,dot,dot,conjTranspose_conjTranspose,leak_star e d r,leak_star d e r]
  unfold rear
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ E E,e.sq,Matrix.mul_assoc _ (1-D) (1-D),(orth_complement d).sq]
  have k := compress_tr D ((1-E)*H*E*(1-D)*H) d
  have g := compress_tr (1-E) (H*E*(1-D)*H*D) (orth_complement e)
  simp only [← Matrix.mul_assoc] at k g
  rw [k,g]
  simp only [Matrix.mul_assoc]
  rw [rotate (1-E)]
  simp only [Matrix.mul_assoc]

/-- Bound the matching difference using leakage and complementary blocks (eq:bessel). -/
lemma match_bound :
    sqF (matchOp H E D) ≤ sqF (leak H E D) + sqF (leak H D E) +
      sqF (rear H D E) + sqF (rear H E D) := by
  have g := sqF_nn ((rear H E D)ᴴ + rear H D E)
  rw [plus,adj] at g
  rw [match_difference e d r,diff,adj,cross e d r]
  linarith only [g]

#print axioms match_bound
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

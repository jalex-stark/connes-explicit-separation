import Connes.GapFormal.BlockBessel

/-! costramp.tex. Positive block compressions of the cutoff. -/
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

include e in
omit [DecidableEq ι] in
/-- One copy of a commuting projector suffices in a compression (sec:ramp). -/
lemma compress_eq (p : E*X = X*E) : E*X*E = X*E := by
  rw [p,Matrix.mul_assoc,e.sq]

include e a in
omit [DecidableEq ι] in
/-- The projection of a commuting positive matrix is positive (sec:ramp). -/
lemma part_pos (p : E*X = X*E) : 0 ≤ X*E := by
  rw [← compress_eq e p]
  exact self_nn a e.star

include e a in
/-- A commuting positive matrix dominates its projection (sec:ramp). -/
lemma part_le (p : E*X = X*E) : X*E ≤ X := by
  rw [← sub_nonneg,← show X*(1-E) = X-X*E by rw [Matrix.mul_sub,Matrix.mul_one]]
  apply part_pos a (orth_complement e)
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,p]

/-- Contribution of a single outcome to the squared distance (sec:ramp). -/
def row (X Y E D : Op ι) := sqF (X*E) + sqF (Y*D) - 2*tr (X*E*Y)

include a e d in
omit [DecidableEq ι] in
/-- Express the matching block cross term as a trace (sec:ramp). -/
lemma cross_dot (p : E*X = X*E) (q : D*Y = Y*D) :
    dot (X*(E*D)) ((E*D)*Y) = tr (X*E*(Y*D)) := by
  rw [dot,conjTranspose_mul,conjTranspose_mul,e.star,d.star,a.posSemidef.isHermitian.eq]
  have k : D*E*X*(E*D*Y) = D*(E*X*E)*(D*Y) := by simp only [Matrix.mul_assoc]
  rw [k,compress_eq e p,Matrix.mul_assoc,rotate D,Matrix.mul_assoc,
    compress_eq d q]

include a b e d in
/-- Bound the outcome contribution by matching and discarded costs (sec:ramp). -/
lemma row_bound (p : E*X = X*E) (q : D*Y = Y*D) :
    row X Y E D ≤ sqF (X*(E*D)-(E*D)*Y) +
      (sqF (X*E*(1-D)) + sqF (Y*D*(1-E))) := by
  have f := bound_right (part_le b d q) (part_pos a e p)
  have c : sqF (E*D*Y) = sqF (Y*D*E) := by
    rw [← adj,conjTranspose_mul,conjTranspose_mul,e.star,d.star,
      b.posSemidef.isHermitian.eq,Matrix.mul_assoc]
  rw [row,diff,c,cross_dot a e d p q,← Matrix.mul_assoc]
  linarith only [f,split_r d (X*E),split_r e (Y*D)]

#print axioms row_bound
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

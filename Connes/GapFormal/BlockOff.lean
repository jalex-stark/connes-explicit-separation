import Connes.GapFormal.BlockMoment

/-! costramp.tex optional joint estimate, control by discarded ends. -/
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

include a in
/-- Squared Frobenius norm is monotone on positive operators (sec:ramp). -/
lemma norm_mono (k : X ≤ Y) : sqF X ≤ sqF Y := by
  have g := a.trans k
  rw [sqF,sqF,dot,dot,a.posSemidef.isHermitian.eq,g.posSemidef.isHermitian.eq]
  exact (bound_right k a).trans (bound_left k g)

include e in
/-- Bound the squared mass lost under projection by the discarded side (sec:ramp). -/
lemma lost_both (k : Xᴴ = X) :
    sqF X - sqF (E*X*E) ≤ 2*sqF (X*(1-E)) := by
  have l := split_l e (X*E)
  rw [← Matrix.mul_assoc] at l
  have m := proj_right e ((1-E)*X)
  rw [Matrix.mul_assoc,← adj ((1-E)*X),conjTranspose_mul,k,
    (orth_complement e).star] at m
  linarith only [m,l,split_r e X]

include e d a in
/-- Charge the loss on one outcome to its discarded block (sec:ramp). -/
lemma off_one (c : D*X = X*D) :
    sqF (X*D) - sqF (E*X*E) ≤ 2*sqF (X*D*(1-E)) := by
  have l := part_pos a d c
  have g := HS.pull_le (part_le a d c) E
  rw [e.star] at g
  have r := norm_mono (self_nn l e.star) g
  linarith only [r,lost_both e l.posSemidef.isHermitian.eq]

include a in
/-- Charge total off-diagonal energy to the sum of mismatched blocks (sec:ramp). -/
lemma off_bound (P R : Projectors F ι) (c : ∀ i, R.E i*X = X*R.E i) :
    sqF (off P X) ≤ 2 * ∑ i, sqF (X*R.E i*(1-P.E i)) := by
  rw [off_sq,HS.diag_sum,← resolve_r R X,← sum_sub_distrib,Finset.mul_sum]
  exact sum_le_sum fun i _ => off_one a (orth P i) (orth R i) (c i)

#print axioms off_bound
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

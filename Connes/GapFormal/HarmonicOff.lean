import Connes.GapFormal.HarmonicSlice

/-! costblock.tex eq:blockloss. The correlation lost on separate blocks
is exactly the contribution from off-diagonal entries of the mean effect. -/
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

variable (P R : Projectors F ι)


/-- The pinching commutes with each outcome projector (eq:blockloss). -/
lemma plain_comm (Z : Op ι) (i : F) : P.E i * pinch P Z = pinch P Z * P.E i :=
  (pinch_left P Z i).trans (pinch_right P Z i).symm

/-- Pull a commuting left factor out of pinching (eq:blockloss). -/
lemma pull_first {J : Op ι} (c : ∀ i, P.E i*J = J*P.E i) (M : Op ι) :
    pinch P (J*M) = J*pinch P M := by
  simp only [pinch,Matrix.mul_sum,← Matrix.mul_assoc,c]

/-- Pull a commuting right factor out of pinching (eq:blockloss). -/
lemma pull_last {J : Op ι} (c : ∀ i, P.E i*J = J*P.E i) (M : Op ι) :
    pinch P (M*J) = pinch P M*J := by
  simp only [pinch,Matrix.sum_mul,Matrix.mul_assoc,← c]

/-- The off-diagonal part has zero pinching (eq:blockloss). -/
lemma zero_off (M : Op ι) : pinch P (off P M) = 0 := by
  rw [off,pinch_sub,diag_id,sub_self]

/-- Pinching the squared off-diagonal part gives the defect (eq:blockloss). -/
lemma off_square (M : Op ι) : pinch P ((off P M)^2) = defectOp P M := by
  rw [pow_two]
  conv_lhs => arg 2; lhs; rw [off]
  rw [Matrix.sub_mul,pinch_sub,pull_first P (plain_comm P M),zero_off,
    Matrix.mul_zero,sub_zero,off,Matrix.mul_sub,pinch_sub,pull_last P (plain_comm P M),
    defectOp,pow_two,pow_two]

/-- Bound the loss of correlation on separate blocks by the off-diagonal energy (eq:blockloss). -/
lemma off_leak (M : Op ι) (u : ℝ) :
    tr (sample Q h P u*M*sample Q h P u*M) -
    (∑ i, tr (slice Q h P i u*M*slice Q h P i u*M)) ≤
    sqF (sample Q h P u*off P M) := by
  let J := sample Q h P u
  have c (i : F) : P.E i*J = J*P.E i := sample_comm Q h P i u
  have e : (∑ i, tr (slice Q h P i u*M*slice Q h P i u*M)) =
      tr (J*pinch P M*J*M) := by
    simp only [pinch,Matrix.mul_sum,Matrix.sum_mul,tr_sum]
    apply sum_congr rfl
    intro i _
    rw [slice_eq,← c i]
    simp only [← Matrix.mul_assoc,c]
    rw [Matrix.mul_assoc _ J (P.E i),← c i,← Matrix.mul_assoc]
  have z : tr (J*off P M*J*pinch P M) = 0 := by
    rw [← pinch_pair,pull_last P c,pull_first P c,zero_off]
    simp [tr]
  rw [e,← tr_sub,← Matrix.sub_mul,← Matrix.sub_mul,← Matrix.mul_sub,← off]
  refine le_trans (le_of_eq ?_) (tr_sq_le _)
  change tr (J*off P M*J*M) = tr (J*off P M*(J*off P M))
  rw [← Matrix.mul_assoc]
  conv_rhs => arg 1; rhs; rw [off]
  rw [Matrix.mul_sub,tr_sub,z,sub_zero]

#print axioms off_square
#print axioms off_leak
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

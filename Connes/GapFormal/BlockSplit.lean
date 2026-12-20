import Connes.GapFormal.BlockWeights

/-! costramp.tex eq:bessel. The four rectangular blocks of H(E−D). -/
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

/-- Matched row of the first discarded column block (eq:bessel). -/
def front (H E D : Op ι) := E * H * E * (1-D)
/-- Complementary row of the first discarded column block (eq:bessel). -/
def rear (H E D : Op ι) := (1-E) * H * E * (1-D)
/-- Matched row of the opposite column block (eq:bessel). -/
def leak (H E D : Op ι) := E * H * ((1-E)*D)
/-- Complementary row of the opposite column block (eq:bessel). -/
def rest (H E D : Op ι) := (1-E) * H * ((1-E)*D)
/-- Difference of the two compressed actions on a common block (eq:bessel). -/
def matchOp (H E D : Op ι) := E*H*E*D - E*D*H*D

/-- Squared cost of changing the projector (eq:bessel). -/
def delta (H E D : Op ι) := sqF (H*(E-D))

/-- Split the squared norm by two complementary row projectors (eq:bessel). -/
lemma split_l (e : Orth E) (Z : Op ι) :
    sqF (E*Z) + sqF ((1-E)*Z) = sqF Z := by
  rw [square_left e,square_left (orth_complement e),← tr_add,← Matrix.add_mul,
    ← Matrix.mul_add,show E+(1-E)=1 by abel,Matrix.mul_one]
  rfl

/-- Split the squared norm by two complementary column projectors (eq:bessel). -/
lemma split_r (e : Orth E) (Z : Op ι) :
    sqF (Z*E) + sqF (Z*(1-E)) = sqF Z := by
  have g := split_l e Zᴴ
  rw [← adj (Z*E),← adj (Z*(1-E)),conjTranspose_mul,conjTranspose_mul,
    e.star,(orth_complement e).star,← adj Z]
  exact g

omit [DecidableEq ι] in
/-- Negation preserves the squared Frobenius norm (eq:bessel). -/
lemma neg_sq (Z : Op ι) : sqF (-Z) = sqF Z := by simp [sqF,dot]

omit [DecidableEq ι] in
/-- Exchanging the projectors preserves the change cost (eq:bessel). -/
lemma delta_sym (H E D : Op ι) : delta H E D = delta H D E := by
  unfold delta
  rw [← neg_sq,← Matrix.mul_neg,neg_sub]

include e d in
/-- Resolve the change cost into four squared block norms (eq:bessel). -/
theorem split_delta (H : Op ι) : delta H E D =
    sqF (front H E D) + sqF (rear H E D) + sqF (leak H E D) + sqF (rest H E D) := by
  have g := split_r d (H*(E-D))
  have l : H*(E-D)*D = -(H*((1-E)*D)) := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,d.sq,Matrix.sub_mul,Matrix.one_mul,
      ← Matrix.mul_neg,neg_sub]
  have r : H*(E-D)*(1-D) = H*E*(1-D) := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.mul_sub D,Matrix.mul_one,d.sq,
      sub_self,sub_zero,Matrix.mul_assoc]
  rw [l,r,neg_sq] at g
  rw [delta,← g,← split_l e (H*((1-E)*D)),← split_l e (H*E*(1-D))]
  unfold front rear leak rest
  simp only [Matrix.mul_assoc]
  abel

#print axioms split_delta
end Block
end Grove
end MIPStar.GapFormal.ScalePrice

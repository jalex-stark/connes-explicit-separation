import Connes.GapFormal.Stack

/-! Dinur/paper/costdirect.tex eq:dualtest. Paired and different
summaries are orthogonal parts of simultaneous success. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Stack
variable {A ι κ : Type} [Fintype ι] [Fintype κ]
  (H K : Stack A ι)

/-- Opposite-side commutation on a common joint space (eq:dualtest). -/
def Across := ∀ a b, H.E a*K.E b = K.E b*H.E a

/-- Opposite tensor lifts commute for every pair of labels (eq:dualtest). -/
lemma tensor_across [DecidableEq ι] [DecidableEq κ] (L : Stack A κ) :
    Across (H.onLeft (κ:=κ)) (L.onRight (ι:=ι)) := by
  intro a b
  simp only [onLeft,onRight,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

variable [Fintype A]

/-- Common support where both families report an outcome (eq:dualtest). -/
def live := H.S*K.S
/-- Sum of the projections with matching labels (eq:dualtest). -/
def paired := ∑ a, H.E a*K.E a
/-- Part of the common support with different labels (eq:dualtest). -/
def miss := live H K - paired H K

/-- Distance using successful readouts on opposite vectors (eq:dualtest). -/
def dist (u v : ι → ℂ) :=
  ∑ a, N₂ ((H.E a*K.S) *ᵥ u - (H.S*K.E a) *ᵥ v)

namespace Across
variable {H K} (h : H.Across K)
include h

omit [Fintype A] in
/-- Reverse the order of the two commuting families (eq:dualtest). -/
lemma symm : K.Across H := fun b a => (h a b).symm

/-- Each effect commutes with the opposite total support (eq:dualtest). -/
lemma lump (a : A) : H.E a*K.S = K.S*H.E a := by
  rw [S,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun b _ => h a b

/-- The two total supports commute (eq:dualtest). -/
lemma both : H.S*K.S = K.S*H.S := by
  unfold S
  rw [Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun a _ => h.lump a

/-- Simultaneous success is an orthogonal projection (eq:dualtest). -/
lemma alive : Orth (live H K) := H.total.joint K.total h.both

/-- The joint effects with equal labels form an orthogonal family (eq:dualtest). -/
def diagonal {H K : Stack A ι} (h : H.Across K) : Stack A ι where
  E a := H.E a*K.E a
  orth a := (H.orth a).joint (K.orth a) (h a a)
  disjoint a b e := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (H.E a),← h b a,← Matrix.mul_assoc,
      H.disjoint a b e,Matrix.zero_mul,Matrix.zero_mul]

/-- The sum of matching joint effects is a projection (eq:dualtest). -/
lemma good : Orth (paired H K) := h.diagonal.total

/-- Matching labels lie inside the joint support (eq:dualtest). -/
lemma supports : live H K*paired H K = paired H K := by
  rw [live,paired,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_assoc,← Matrix.mul_assoc K.S,← h.lump,Matrix.mul_assoc (H.E a),
    K.one,← Matrix.mul_assoc,H.one]

/-- The matching projection is unchanged by right multiplication by the joint support
(eq:dualtest). -/
lemma supports' : paired H K*live H K = paired H K := by
  have e := congrArg Matrix.conjTranspose h.supports
  rwa [conjTranspose_mul,h.alive.star,h.good.star] at e

/-- The remaining mismatched outcomes form an orthogonal projection (eq:dualtest). -/
theorem mismatch : Orth (miss H K) where
  star := by rw [miss,conjTranspose_sub,h.alive.star,h.good.star]
  sq := by
    rw [miss,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,h.alive.sq,h.supports,h.supports',
      h.good.sq,sub_self,sub_zero]

end Across
end Stack

#print axioms Stack.tensor_across
#print axioms Stack.Across.mismatch
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.HarmonicSpace

/-! costblock.tex eq:blockaux. I−S′ and its restrictions. -/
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


/-- Complement of the squared difference of two projectors (eq:blockaux). -/
def keepOp (E D : Op ι) := 1-(E-D)^2

/-- The complementary operator is symmetric in the projectors (eq:blockaux). -/
lemma keep_flip (E D : Op ι) : keepOp E D = keepOp D E := by
  rw [keepOp,keepOp,← neg_sub E D,pow_two,pow_two,neg_mul_neg]

include e in
omit [DecidableEq ι] in
/-- An orthogonal projector is positive (eq:blockaux). -/
lemma ortho_pos : 0 ≤ E := (gram_nn E).trans_eq (by rw [e.star,e.sq])

include e d

/-- Resolve the squared difference into two complementary compressions (eq:blockaux). -/
lemma split_square :
    (E-D)^2 = E*(1-D)*E + (1-E)*D*(1-E) := by
  simp only [pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,e.sq,d.sq,
    Matrix.mul_assoc]
  abel

/-- The complementary operator is positive (eq:blockaux). -/
lemma keep_pos : 0 ≤ keepOp E D := by
  have m : keepOp E D = E*D*E + (1-E)*(1-D)*(1-E) := by
    rw [keepOp,split_square e d]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,e.sq]
    abel
  rw [m]
  exact add_nonneg (self_nn (ortho_pos d) e.star)
    (self_nn (ortho_pos (orth_complement d)) (orth_complement e).star)

/-- The complementary operator is at most the identity (eq:blockaux). -/
lemma keep_le : keepOp E D ≤ 1 :=
  sub_le_self _ (sq_pos (by rw [conjTranspose_sub,e.star,d.star]))

/-- Restrict the complement on the right by the first projector (eq:blockaux). -/
lemma keep_left : keepOp E D * E = E*D*E := by
  simp only [keepOp,pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,e.sq,d.sq,
    Matrix.mul_assoc]
  abel

/-- Restrict the complement on the left by the first projector (eq:blockaux). -/
lemma keep_right : E * keepOp E D = E*D*E := by
  have g := congrArg Matrix.conjTranspose (keep_left e d)
  simpa only [conjTranspose_mul,e.star,d.star,(keep_pos e d).posSemidef.isHermitian.eq,
    Matrix.mul_assoc] using g

#print axioms keep_pos
#print axioms keep_right
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

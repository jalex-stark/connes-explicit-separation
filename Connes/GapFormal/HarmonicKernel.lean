import Connes.GapFormal.HarmonicCosine

/-! costblock.tex eq:blockaux. Common null space of the two compressions. -/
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


variable (U V : Op ι)

include e in
omit [DecidableEq ι] in
/-- Compressing twice by the same projector has no further effect (eq:blockaux). -/
lemma clip_id : clip E (clip E U) = clip E U := by
  simp only [clip_apply,← Matrix.mul_assoc,e.sq]
  rw [Matrix.mul_assoc _ E E,e.sq]

include e in
omit [DecidableEq ι] in
/-- Pairing with a projection compression gives the squared compressed norm (eq:blockaux). -/
lemma clip_norm : dot U (clip E U) = sqF (clip E U) := by
  rw [sqF,clip_dot e.star,clip_id e]

include e d

omit [DecidableEq ι] in
/-- Split a matrix into the sum of the two compressions and a common kernel term (eq:blockaux). -/
lemma decompose :
    ∃ V Z, clip E Z = 0 ∧ clip D Z = 0 ∧ U = (clip E V + clip D V) + Z := by
  have r (X Y : Op ι) :
      dot ((clip E+clip D) X) Y = dot X ((clip E+clip D) Y) := by
    simp only [LinearMap.add_apply,dot_addL,dot_addR,clip_dot e.star,clip_dot d.star]
  obtain ⟨V,Z,g,k⟩ := split_space _ r U
  have c := congrArg (dot Z) g
  simp only [LinearMap.add_apply,dot_addR,clip_norm e,clip_norm d] at c
  rw [show dot Z 0 = 0 by simp [dot,tr]] at c
  refine ⟨V,Z,Optimize.frobenius_zero _ ?_,Optimize.frobenius_zero _ ?_,k⟩
  all_goals linarith only [c,sqF_nn (clip E Z),sqF_nn (clip D Z)]

/-- Compute complementary compression on the range of the first compression (eq:blockaux). -/
lemma on_range : clip (keepOp E D) (clip E U) = clip E (clip D (clip E U)) := by
  simp only [clip_apply]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,keep_left e d,Matrix.mul_assoc _ E (keepOp E D),
    keep_right e d]
  simp only [Matrix.mul_assoc]

#print axioms decompose
#print axioms on_range
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

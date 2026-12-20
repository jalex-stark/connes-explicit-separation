import Connes.GapFormal.HarmonicKernel

/-! costblock.tex eq:blockaux. The excess vanishes on either compression range. -/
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


/-- Subtract the complementary compression and squared compression difference from identity
(eq:blockaux). -/
def excess (E D : Op ι) : Op ι →ₗ[ℝ] Op ι :=
  LinearMap.id - clip (keepOp E D) - (clip E-clip D).comp (clip E-clip D)

/-- Evaluate the residual map on an individual matrix (eq:blockaux). -/
lemma excess_eq (U : Op ι) :
    excess E D U = U - clip (keepOp E D) U -
      (clip E (clip E U - clip D U) - clip D (clip E U - clip D U)) := rfl

include e d
variable (U V : Op ι)

/-- The residual map kills the first compression range (eq:blockaux). -/
lemma kills_left : excess E D (clip E U) = 0 := by
  rw [excess_eq,on_range e d,clip_id e,map_sub,map_sub,clip_id e,clip_id d]
  abel

/-- The residual map kills the second compression range (eq:blockaux). -/
lemma kills_right : excess E D (clip D U) = 0 := by
  rw [excess_eq,keep_flip,on_range d e,clip_id d,map_sub,map_sub,clip_id e,clip_id d]
  abel

/-- Write the residual pairing in terms of the two compression differences (eq:blockaux). -/
lemma excess_dot :
    dot U (excess E D V) = dot U V - dot U (clip (keepOp E D) V) -
      dot (clip E U - clip D U) (clip E V - clip D V) := by
  simp only [excess_eq,dot_subL,clip_dot e.star,clip_dot d.star,dot_subR,map_sub]
  abel

/-- The residual linear map is symmetric (eq:blockaux). -/
lemma excess_sym :
    dot (excess E D U) V = dot U (excess E D V) := by
  rw [dot_sym,excess_dot e d,excess_dot e d,dot_sym V U,dot_sym V,
    clip_dot (keep_pos e d).posSemidef.isHermitian.eq,dot_sym (clip E V-clip D V)]

#print axioms kills_left
#print axioms kills_right
#print axioms excess_sym
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

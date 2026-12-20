import Connes.GapFormal.HarmonicRemainder

/-! costblock.tex eq:blockaux. Positivity tested on arbitrary matrices. -/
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


variable (U : Op ι)

/-- The pairing of a matrix with its contractive compression is at most its squared norm
(eq:blockaux). -/
lemma clip_contract {V : Op ι} (p : 0 ≤ V) (r : V ≤ 1) :
    dot U (clip V U) ≤ sqF U := by
  have v := p.posSemidef.isHermitian.eq
  have c := (sq_contr p r).trans r
  rw [pow_two] at c
  have k : sqF (clip V U) ≤ sqF U :=
    (HS.right (show V*Vᴴ ≤ 1 by rw [v]; exact c) (V*U)).trans
      (HS.left (show Vᴴ*V ≤ 1 by rw [v]; exact c) U)
  have g := sqF_nn (U-clip V U)
  rw [diff] at g
  linarith only [g,k]

include e d

/-- The residual quadratic form is nonnegative (eq:blockaux). -/
theorem excess_nonneg : 0 ≤ dot U (excess E D U) := by
  obtain ⟨V,Z,p,q,r⟩ := decompose e d U
  rw [r,map_add,map_add,kills_left e d,kills_right e d,zero_add,zero_add,
    dot_addL,← excess_sym e d,map_add,kills_left e d,kills_right e d,zero_add,
    show dot (0 : Op ι) (Z) = 0 by simp [dot,tr],zero_add,excess_dot e d,p,q,sub_self]
  rw [show dot (0 : Op ι) 0 = 0 by simp [dot,tr],sub_zero]
  exact sub_nonneg.mpr (clip_contract Z (keep_pos e d) (keep_le e d))

/-- Bound the difference of the two compressions retaining the complementary pairing
(eq:blockaux). -/
theorem clip_bound :
    sqF (E*U*E-D*U*D) ≤ sqF U - dot U (keepOp E D*U*keepOp E D) := by
  have k := excess_nonneg e d U
  rw [excess_dot e d] at k
  exact sub_nonneg.mp k

#print axioms clip_bound
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

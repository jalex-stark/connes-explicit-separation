import Connes.GapFormal.ResidualPrice

/-! Dinur/paper/costrest.tex and costbatch.tex. The positive
matrix lost when pinching before squaring. -/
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

variable (P : Projectors A ι) (X : Op ι)

/-- Difference between pinching a square and squaring the pinching (sec:inspect). -/
def defectOp := pinch P (X^2) - (pinch P X)^2

/-- Expand the square of a pinched operator into diagonal blocks (sec:inspect). -/
lemma square_pinched :
    (pinch P X)^2 = ∑ a, P.E a * X * P.E a * X * P.E a := by
  rw [pow_two]
  conv_lhs => rhs; rw [pinch]
  simp only [Matrix.mul_sum,← Matrix.mul_assoc,pinch_right]

/-- Express the difference as a sum of excursions outside each block (sec:inspect). -/
lemma defect_eq :
    defectOp P X = ∑ a, P.E a * X * (1-P.E a) * X * P.E a := by
  rw [defectOp,square_pinched]
  simp only [pinch,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,← Matrix.mul_assoc,
    pow_two,sum_sub_distrib]

/-- The pinching defect is positive (sec:inspect). -/
lemma defect_pos (h : Xᴴ = X) : 0 ≤ defectOp P X := by
  rw [defect_eq]
  refine sum_nonneg fun a _ => ?_
  have e := sand_nn (sub_nonneg.mpr (proj_le (orth P a))) (X * P.E a)
  simpa only [conjTranspose_mul,h,(orth P a).star,Matrix.mul_assoc] using e

/-- The defect is bounded by the pinched square (sec:inspect). -/
lemma defect_le (h : Xᴴ = X) : defectOp P X ≤ pinch P (X^2) :=
  sub_le_self _ (Channel.sq_pos (by rw [pinch_star,h]))

/-- Pinching fixes its own defect operator (sec:inspect). -/
lemma defect_pinched : pinch P (defectOp P X) = defectOp P X := by
  apply BridgeWalsh.proj_ext P
  intro i
  have c (Y : Op ι) : Commute (P.E i) (pinch P Y) :=
    (pinch_left P Y i).trans (pinch_right P Y i).symm
  have e : Commute (P.E i) (defectOp P X) :=
    (c (X^2)).sub_right ((c X).pow_right 2)
  rw [pinch_right,e.eq,Matrix.mul_assoc,(orth P i).sq]

#print axioms defect_eq
#print axioms defect_pos
#print axioms defect_pinched
end Grove
end MIPStar.GapFormal.ScalePrice

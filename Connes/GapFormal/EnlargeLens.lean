import Connes.GapFormal.AllComparisons
import Connes.Dinur.BridgePVM.Refine

/-! Dinur/paper/costdirect.tex eq:dualtest. Use a common dilation
for all decoder measurements. Extend each original observable with
a fixed default answer off the embedded subspace. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Enlarge
open BridgePath
variable {ι κ L D X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype L] [Fintype D] [Fintype X]
    (l : Dilation L ι ι) (r : Dilation L κ κ)

/-- Transport an operator by the local dilation isometry (eq:dualtest). -/
def push (M : Op ι) := l.W*M*l.Wᴴ

/-- The pushed operator intertwines the original action through the isometry (eq:dualtest). -/
lemma push_W (M : Op ι) : push l M*l.W = l.W*M := by
  rw [push,Matrix.mul_assoc,l.iso,Matrix.mul_one]

/-- Pushing an operator commutes with adjoint (eq:dualtest). -/
lemma push_star (M : Op ι) : (push l M)ᴴ = push l Mᴴ := by
  rw [push,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,push,Matrix.mul_assoc]

/-- Pushing operators preserves their product (eq:dualtest). -/
lemma push_mul (M N : Op ι) : push l M*push l N = push l (M*N) := by
  rw [show push l N = l.W*N*l.Wᴴ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,
    push_W,Matrix.mul_assoc l.W M N]
  rfl

/-- The isometric push preserves positive semidefinite order at zero (eq:dualtest). -/
lemma push_pos {M : Op ι} (h : 0 ≤ M) : 0 ≤ push l M :=
  (h.posSemidef.mul_mul_conjTranspose_same _).nonneg

/-- Projection complementary to the image of the isometry (eq:dualtest). -/
def rest : Op (Fin l.n) := 1-push l 1

/-- The image complement is an orthogonal projection (eq:dualtest). -/
lemma rest_orth : Orth (rest l) := by
  refine ⟨by rw [rest,conjTranspose_sub,conjTranspose_one,push_star,conjTranspose_one],?_⟩
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,push_mul,
    Matrix.one_mul,sub_self,sub_zero]

/-- The image complement is positive semidefinite (eq:dualtest). -/
lemma rest_pos : 0 ≤ rest l := by
  have e := (posSemidef_conjTranspose_mul_self (rest l)).nonneg
  rwa [(rest_orth l).star,(rest_orth l).sq] at e

/-- A pushed operator annihilates the complement on the right (eq:dualtest). -/
lemma push_rest (M : Op ι) : push l M*rest l = 0 := by
  rw [rest,Matrix.mul_sub,Matrix.mul_one,push_mul,Matrix.mul_one,sub_self]

/-- The complement annihilates every pushed operator on the left (eq:dualtest). -/
lemma rest_push (M : Op ι) : rest l*push l M = 0 := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,push_mul,Matrix.one_mul,sub_self]

variable [DecidableEq D] (b : D) (P : Lens D ι)

/-- Extend the measurement by placing the complementary outcome at a designated answer
(eq:dualtest). -/
def extend : Lens D (Fin l.n) where
  E a := push l (P.E a)+if a=b then rest l else 0
  pos a := add_nonneg (push_pos l (P.pos a)) (by split; exact rest_pos l; exact le_rfl)
  sum := by
    rw [sum_add_distrib,sum_ite_eq' univ b,if_pos (mem_univ _)]
    unfold push
    rw [← Matrix.sum_mul,← Matrix.mul_sum,P.sum,rest,push,add_sub_cancel]
  proj a := by
    by_cases h : a = b
    · simp only [h,if_true,Matrix.add_mul,Matrix.mul_add,push_mul,P.proj,push_rest,rest_push,
        (rest_orth l).sq,zero_add,add_zero]
    · simp only [if_neg h,add_zero,push_mul,P.proj]
  cut := push l P.cut
  hermitian := by rw [push_star,P.hermitian]
  twice := by rw [push_mul,P.twice]
  commute a := by
    simp only [Matrix.mul_add,Matrix.add_mul,push_mul,P.commute]
    split <;> simp only [rest_push,push_rest,Matrix.mul_zero,Matrix.zero_mul]

/-- The extended effects act as the original effects on embedded vectors (eq:dualtest). -/
lemma extend_W (a : D) : (extend l b P).E a*l.W = l.W*P.E a := by
  simp only [extend,Matrix.add_mul,push_W]
  split
  · rw [rest,Matrix.sub_mul,Matrix.one_mul,push_W,Matrix.mul_one,sub_self,add_zero]
  · rw [Matrix.zero_mul,add_zero]

/-- Compressing an extended effect recovers the original measurement (eq:dualtest). -/
lemma compressed (a : D) : l.Wᴴ*(extend l b P).E a*l.W = P.E a := by
  rw [Matrix.mul_assoc,extend_W,← Matrix.mul_assoc,l.iso,Matrix.one_mul]

end Enlarge
#print axioms Enlarge.push_mul
#print axioms Enlarge.extend
#print axioms Enlarge.compressed
end MIPStar.GapFormal.ScalePrice

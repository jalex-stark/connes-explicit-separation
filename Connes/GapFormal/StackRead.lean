import Connes.GapFormal.Across

/-! Dinur/paper/costdirect.tex eq:separate. Realize a comparison of
two local summaries by grouping the fine answers of the same lenses. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Stack
variable {A B L ι κ : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : Lens A ι) (Q : Lens B κ) (f : A → L) (g : B → L)

/-- Group left outcomes by their reported summary and lift them to the joint space (eq:separate). -/
def readL : Stack L (ι × κ) := (complete (group P.toProjectors f)).onLeft
/-- Group right outcomes by their reported summary and lift them to the joint space
(eq:separate). -/
def readR : Stack L (ι × κ) := (complete (group Q.toProjectors g)).onRight

/-- The left summary measurement has full support (eq:separate). -/
lemma readL_S : (readL (κ:=κ) P f).S = 1 := by
  rw [readL,left_S,complete_S,one_kronecker_one]

/-- The right summary measurement has full support (eq:separate). -/
lemma readR_S : (readR (ι:=ι) Q g).S = 1 := by
  rw [readR,right_S,complete_S,one_kronecker_one]

/-- The two summary measurements commute across players (eq:separate). -/
lemma reads : (readL P f).Across (readR Q g) := tensor_across _ _

/-- Both players always return a summary (eq:separate). -/
lemma full : live (readL P f) (readR Q g) = 1 := by
  rw [live,readL_S,readR_S,Matrix.one_mul]

/-- Expand the matching projection as the sum over all agreeing fine outcomes (eq:separate). -/
lemma diagonal_read (a : A) (b : B) :
    paired (readL P f) (readR Q g) * (P.E a ⊗ₖ Q.E b) =
      if f a = g b then P.E a ⊗ₖ Q.E b else 0 := by
  have h (l : L) :
      (readL P f).E l*(readR Q g).E l =
      BridgeHybrid.part P.toProjectors f l ⊗ₖ BridgeHybrid.part Q.toProjectors g l := by
    simp only [readL,readR,onLeft,onRight,complete,BridgeHybrid.group,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul]
  rw [paired,Matrix.sum_mul,sum_eq_single (f a)]
  · rw [h,← mul_kronecker_mul,part_mul,part_mul,if_pos rfl]
    by_cases e : f a = g b
    · rw [if_pos e,if_pos e.symm]
    · rw [if_neg e,if_neg (Ne.symm e),kronecker_zero]
  · intro l _ hl
    rw [h,← mul_kronecker_mul,part_mul,if_neg (Ne.symm hl),zero_kronecker]
  · simp

/-- The wrong-summary projection as a subevent of rejection (eq:separate). -/
theorem read_miss :
    miss (readL P f) (readR Q g) = losing P Q (fun a b => decide (f a ≠ g b)) := by
  apply proj_ext (BridgeWalsh.product P.toProjectors Q.toProjectors)
  rintro ⟨a,b⟩
  rw [miss,full,Matrix.sub_mul,Matrix.one_mul,losing,select_apply]
  simp only [BridgeWalsh.product,diagonal_read,decide_eq_true_eq]
  by_cases e : f a = g b <;> simp [e]

end Stack
#print axioms Stack.reads
#print axioms Stack.read_miss
end MIPStar.GapFormal.ScalePrice

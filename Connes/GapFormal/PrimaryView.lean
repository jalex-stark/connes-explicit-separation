import Connes.GapFormal.RemoteView

/-! Dinur/paper/costweighted.tex eq:bothC. The primary opposite
view is the mean field POVM. Its agreement is a positive contraction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

variable (D : Scan F ι)
/-- Require the two families of line projectors to commute (eq:bothC). -/
def Oppose := ∀ z w a, side S ((D.P z w).E a)
/-- Use the opposite mean point measurement as a view (eq:bothC). -/
def primary : View F ι := fun z => (D.M z).E

omit [Nonempty F] in
/-- A mean point effect is positive (eq:bothC). -/
lemma mean_pos (z : Point F) (a : F) : 0 ≤ (S.M z).E a :=
  ((S.M z).posSemidef a).nonneg

omit [Nonempty F] in
/-- A mean point effect is at most the identity (eq:bothC). -/
lemma mean_le (z : Point F) (a : F) : (S.M z).E a ≤ 1 := by
  rw [← (S.M z).sum_eq_one]
  exact single_le_sum (f:=(S.M z).E) (fun a _ => mean_pos S z a) (mem_univ _)

omit [Nonempty F] in
/-- The squared mean point effects sum to at most the identity (eq:bothC). -/
lemma mean_sq (z : Point F) : ∑ a, ((S.M z).E a)^2 ≤ 1 :=
  (sum_le_sum fun a _ => sq_contr (mean_pos S z a) (mean_le S z a)).trans_eq
    (S.M z).sum_eq_one

variable (h : Oppose S D)
include h

omit [Nonempty F] in
/-- Commuting line families give a valid primary view (eq:bothC). -/
lemma main_valid : Valid S (primary D) where
  herm := mean_star D
  bound := mean_sq D
  remote z a y w c :=
    (mix_comm (D.lines z) (fun v => (D.P z v).E a)
      (fun v => (h z v a y w c).symm)).symm

/-- Primary agreement is positive (eq:bothC). -/
theorem main_pos : 0 ≤ valueOp S (primary D) := by
  unfold valueOp
  refine mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => ?_
  exact (mean_comm S ((main_valid S D h).remote z a) z a).symm.mul_nonneg
    (mean_pos S z a) (mean_pos D z a)

/-- Primary agreement is at most the identity (eq:bothC). -/
theorem main_le : valueOp S (primary D) ≤ 1 := by
  unfold valueOp
  refine mix_le (Pts).pos (Pts).total _ fun z => ?_
  refine (sum_le_sum ?_).trans_eq (S.M z).sum_eq_one
  intro a _
  have hc := (mean_comm S ((main_valid S D h).remote z a) z a).symm
  have e := ((Commute.one_right _).sub_right hc).mul_nonneg (mean_pos S z a)
    (sub_nonneg.mpr (mean_le D z a))
  rw [Matrix.mul_sub,Matrix.mul_one] at e
  exact sub_nonneg.mp e

#print axioms main_valid
#print axioms main_pos
#print axioms main_le
end Channel
end MIPStar.GapFormal.ScalePrice

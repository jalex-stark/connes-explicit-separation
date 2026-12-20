import Connes.GapFormal.SuccessMean

/-! Dinur/paper/costdirect.tex eq:dualtest. Group any subset of a
decoder's outcomes by a predicted field element. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Stack
open BridgePath
variable {A G ι : Type} [Fintype A] [Fintype G] [Fintype ι]
  [DecidableEq ι] [DecidableEq A]
  (P : Projectors G ι) (ok : G → Bool) (f : G → A)

/-- The failed labels do not contribute to any entry (eq:dualtest). -/
def predict : Stack A ι where
  E a := BridgeWalsh.select P fun u => ok u && decide (f u = a)
  orth _ := HS.choose_orth _ _
  disjoint a b h := by
    apply BridgeWalsh.proj_ext P
    intro u
    rw [Matrix.mul_assoc,select_apply,Matrix.zero_mul]
    split
    · rename_i he
      have h' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp he).2
      rw [select_apply]
      simp [h',Ne.symm h]
    · rw [Matrix.mul_zero]

omit [Fintype A] in
/-- A predicted effect retains exactly the successful fine outcomes with its label (eq:dualtest). -/
lemma predict_at (a : A) (u : G) :
    (predict P ok f).E a*P.E u =
      if ok u ∧ f u = a then P.E u else 0 := by
  simp only [predict,select_apply,Bool.and_eq_true,decide_eq_true_eq]

/-- The support of the predictions equals the successful decoder outcomes (eq:dualtest). -/
theorem predict_sum : (predict P ok f).S = BridgeWalsh.select P ok := by
  apply BridgeWalsh.proj_ext P
  intro u
  rw [S,Matrix.sum_mul,select_apply,sum_eq_single (f u)]
  · simp [predict_at]
  · intro b _ h
    rw [predict_at,if_neg (fun e => h e.2.symm)]
  · simp

/-- Keeping every outcome gives the complete grouped readout (eq:dualtest). -/
lemma all_labels :
    predict P (fun _ => true) f = complete (HS.coarse P f) := by
  have h : (predict P (fun _ => true) f).E = (complete (HS.coarse P f)).E := by
    funext a
    apply BridgeWalsh.proj_ext P
    intro u
    simp only [predict_at,complete,HS.coarse_fine,true_and]
  cases he : predict P (fun _ => true) f
  cases hf : complete (HS.coarse P f)
  rw [he,hf] at h
  simp only [Stack.mk.injEq]
  exact h

/-- A prediction without a failure event has full support (eq:dualtest). -/
lemma predict_true : (predict P (fun _ => true) f).S = 1 := by
  rw [all_labels,complete_S]

/-- Projecting onto success keeps a successful effect and sends the other effects to zero
(eq:dualtest). -/
theorem predict_select (u : G) :
    (predict P ok f).S*P.E u = if ok u then P.E u else 0 := by
  rw [predict_sum,select_apply]

end Stack
#print axioms Stack.predict
#print axioms Stack.predict_sum
#print axioms Stack.all_labels
end MIPStar.GapFormal.ScalePrice

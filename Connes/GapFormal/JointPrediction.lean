import Connes.GapFormal.SuccessRead

/-! Dinur/paper/costdirect.tex, resolve the two successful labels on
their actual joint law. Failure on either side contributes zero. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Stack
variable {A G H ι κ : Type} [Fintype A] [Fintype G] [Fintype H] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq A]
  (P : Projectors G ι) (Q : Projectors H κ) (s : G → Bool) (t : H → Bool)
  (f : G → A) (g : H → A)


/-- Joint projection onto unequal successful predictions (sec:direct). -/
def mismatch :=
  miss (predict P s f).onLeft (predict Q t g).onRight

/-- The disagreement event is an orthogonal projection (sec:direct). -/
lemma mismatch_orth : Orth (mismatch P Q s t f g) :=
  (tensor_across (predict P s f) (predict Q t g)).mismatch

/-- Characterize simultaneous success on one pair of fine outcomes (sec:direct). -/
lemma live_at (i : G) (j : H) :
    live (predict P s f).onLeft (predict Q t g).onRight*(P.E i ⊗ₖ Q.E j) =
      if s i ∧ t j then P.E i ⊗ₖ Q.E j else 0 := by
  rw [live,left_S,right_S,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
    ← mul_kronecker_mul,predict_select,predict_select]
  by_cases a : s i <;> by_cases b : t j <;> simp [a,b]

/-- Characterize simultaneous success with equal predictions on one outcome pair (sec:direct). -/
lemma paired_at (i : G) (j : H) :
    paired (predict P s f).onLeft (predict Q t g).onRight*(P.E i ⊗ₖ Q.E j) =
      if s i ∧ t j ∧ f i = g j then P.E i ⊗ₖ Q.E j else 0 := by
  simp only [paired,onLeft,onRight,Matrix.sum_mul,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,predict_at]
  rw [sum_eq_single (f i)]
  · by_cases a : s i <;> by_cases b : t j <;> by_cases c : f i = g j <;>
      simp [a,b,c]
    simp [Ne.symm c]
  · intro a _ h
    rw [if_neg (fun e => h e.2.symm),zero_kronecker]
  · simp

/-- Boolean test that both predictions succeed and differ (sec:direct). -/
def disagree (i : G) (j : H) := s i && t j && decide (f i ≠ g j)

/-- Identify the mismatch projection with selection by the disagreement predicate (sec:direct). -/
theorem mismatch_projection :
    mismatch P Q s t f g = BridgeWalsh.select (BridgeWalsh.product P Q)
      (fun z => disagree s t f g z.1 z.2) := by
  apply BridgeWalsh.proj_ext (BridgeWalsh.product P Q)
  rintro ⟨i,j⟩
  rw [select_apply,mismatch,miss,Matrix.sub_mul]
  simp only [BridgeWalsh.product,live_at,paired_at,disagree]
  by_cases a : s i <;> by_cases b : t j <;> by_cases c : f i = g j <;> simp [a,b,c]

/-- The squared norm in the mismatch projection is the joint disagreement mass (sec:direct). -/
theorem mismatch_event (u : ι × κ → ℂ) :
    N₂ (mismatch P Q s t f g *ᵥ u) = event u P Q (disagree s t f g) := by
  rw [(mismatch_orth P Q s t f g).energy,mismatch_projection]
  simp only [BridgeWalsh.select,Fintype.sum_prod_type,event,sum_mulVec,ip_sum_r]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · simp [ip]

end Stack
#print axioms Stack.mismatch_projection
#print axioms Stack.mismatch_event
end MIPStar.GapFormal.ScalePrice

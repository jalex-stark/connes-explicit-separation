import Connes.GapFormal.JointData
import Connes.GapFormal.BatchIdentity

/-! Dinur/paper/costweighted.tex eq:bothprice. Supply the spectral
comparison hypotheses from one orientation of the actual measurements. -/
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

variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
local notation "Pts" => (Draw.uniform (Point F))

variable (H : Scan F ι) (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
  (k : Masks F) (h : k.Fits b) (p : Oppose S H) (q : ∀ t, S.free (Q t))

/-- Failure of the ordinary point comparison (eq:bothprice). -/
def ordinary := 1 - valueOp S (primary H)
/-- Combined scalar and batch failure with the corrected batch weight (eq:bothprice). -/
def mixedLoss := Fee.m • ordinary S H + batchPart S b Q
/-- Mixture of the primary and conditional batch views (eq:bothprice). -/
def combined := blend (primary H) (BatchView.view k b Q h)

/-- Agreement with the mixture is the complement of mixed failure (eq:bothprice). -/
lemma mix_value :
    valueOp S (combined H b Q k h) = 1 - mixedLoss S H b Q := by
  rw [combined,value_mix,BatchView.normalized,mixedLoss,batchPart,ordinary,Fee.scale,
    div_eq_mul_inv]
  module

include p in
/-- The ordinary failure is positive (eq:bothprice). -/
lemma ordinary_pos : 0 ≤ ordinary S H := sub_nonneg.mpr (main_le S H p)

include p in
/-- The ordinary failure is bounded by the identity (eq:bothprice). -/
lemma ordinary_le : ordinary S H ≤ 1 := sub_le_self _ (main_pos S H p)

include p q in
/-- The mixed failure is at most the total weight (eq:bothprice). -/
lemma mix_upper : mixedLoss S H b Q ≤ (1+ε) • (1 : Op ι) := by
  rw [← Fee.rate,add_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left (ordinary_le S H p) m_pos.le)
    (smul_le_smul_of_nonneg_left (miss_le S b Q q) sc_pos.le)

include q h in
/-- Retain the scalar term and batch square when bounding leakage (eq:bothprice). -/
lemma reserve_bound : lossOp S ≤ Fee.s • mixedLoss S H b Q -
    reserve (mixedLoss S H b Q) (ordinary S H) := by
  refine (joint_order S b Q q k h).trans_eq ?_
  rw [reserve,mixedLoss,add_sub_cancel_left,smul_add,smul_smul]
  abel

include p q in
/-- Supply the joint spectral hypotheses from one orientation of the game (eq:bothprice). -/
theorem joint_play : Joint (mixedLoss S H b Q) (ordinary S H)
    (variance (combined H b Q k h)) (variance (primary H)) (spent S) (D S (spent S)) := by
  have v := main_valid S H p
  have w := BatchView.valid k b Q h S q
  have a : Valid S (combined H b Q k h) := blend_valid S _ _ v w
  have eq := mix_value S H b Q k h
  have hc := bothC S _ _ v w
  change valueOp S (blend (primary H) (BatchView.view k b Q h)) = _ at eq
  rw [eq] at hc
  have e : valueOp S (primary H) - (1 - mixedLoss S H b Q) =
      mixedLoss S H b Q - ordinary S H := by unfold ordinary; abel
  rw [e] at hc
  refine ⟨add_nonneg (smul_nonneg m_pos.le (ordinary_pos S H p)) (batch_pos S b Q q),
    mix_upper S H b Q p q,ordinary_pos S H p,ordinary_le S H p,a.var_pos,hc.1,hc.2,
    spent_pos S,spent_le S,keep_comm S _ a,?_,?_⟩
  · rw [← eq]
    refine (next_step S _ a).trans ?_
    exact add_le_add (add_le_add (smul_le_smul_of_nonneg_left
      (reserve_bound S H b Q k h q) (sub_nonneg.mpr alpha_lt.le)) le_rfl) le_rfl
  · have he := open_first S _ a
    rw [mix_value,sub_sub_cancel] at he
    exact he

#print axioms joint_play
end Channel
end MIPStar.GapFormal.ScalePrice

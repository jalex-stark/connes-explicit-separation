import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costweighted.tex. The batch view represents exactly
the normalized agreement (B_h − χ I)/(1−χ) on the averaged field data. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
namespace BatchView
open Curve
variable [Field F] [DecidableEq ι] (m : Masks F) (b : Codes.Bundle F)
  (Q : Batch F → Projectors Digest ι) (h : m.Fits b) (S : Scan F ι)

/-- Agreement at a specified point using the sampled key and slot (sec:weighted). -/
def hitScore (x : Point F) (a : Sample F) :=
  score S x (key b a) (report Q a)

/-- Recover batch failure from agreement at the sampled point (sec:weighted). -/
lemma actual :
    S.miss b Q = 1 - mix (draw b).w (fun a => hitScore b Q S (point b a) a) := by
  rw [Scan.miss,draw,m_product,← m_const (bunch F b.law) (1 : Op ι),← m_sub]
  exact m_cong _ fun t => loss_as_score S (member b.slots t) (b.hash t.2.2) (Q t)

/-- Average the centered agreement conditional on the point (sec:weighted). -/
lemma compare (z : Point F) :
    ∑ a, (S.M z).E a * view m b Q h z a =
    (1-chi)⁻¹ • (mix (posterior m b h z).w (hitScore b Q S z) - chi • (1 : Op ι)) := by
  simp only [view,Rj,Matrix.mul_smul,← Finset.smul_sum,← m_left,← m_sum,
    adjust,m_sub,m_const]
  rfl

/-- Compute the batch agreement operator from the true batch failure effect (sec:weighted). -/
theorem normalized :
    valueOp S (view m b Q h) = 1 - (1-chi)⁻¹ • S.miss b Q := by
  have e := m_cond (draw b) (point b) (key b) m.random (conditionalLaw m b h)
    (hitScore b Q S)
  simp only [valueOp,compare,m_scale,m_sub,m_const,actual,posterior,e]
  have g (X : Op ι) :
      (1-chi)⁻¹ • (X - chi • (1 : Op ι)) = 1 - (1-chi)⁻¹ • ((1 : Op ι)-X) := by
    rw [smul_sub,smul_sub,smul_smul]
    norm_num [chi]
    module
  exact g _

end BatchView
end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothprice. Supply the spectral
comparison hypotheses from one orientation of the actual measurements. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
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

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:bothprice and eq:finalbatch.
Combine the two deductions and specialize to the actual primary
and batch measurements. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
open Fee
variable [DecidableEq ι]
variable {T U C V N E : Op ι}
open BridgeLift
namespace Joint
variable (j : Joint T U C V N E)
include j

end Joint
variable [Field F] (S H : Scan F ι) (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)

/-- Specialize the operator price to scalar and batch failures in the game (eq:bothprice). -/
theorem final_batch (k : Masks F) (h : k.Fits b) (p : Oppose S H) (q : ∀ t, S.free (Q t)) :
    D S (spent S) ≤ (2*qP) • ordinary S H + qJ • S.miss b Q -
      credit • variance (primary H) := by
  have j := joint_play S H b Q k h p q
  refine (j.bothprice (main_valid S H p).var_pos.posSemidef.isHermitian.eq
    (D_pos S _ (spent_pos S)).posSemidef.isHermitian.eq).trans_eq ?_
  unfold mixedLoss batchPart qP qJ
  module

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:finalbatch. A local finite
matrix algebra acting as one tensor factor of the players' space. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

/-- Positive real algebra action of local matrices on the joint system (eq:finalbatch). -/
structure Actor (ι τ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] where
  op : Op ι →ₐ[ℝ] Op τ
  positive : ∀ {X}, 0 ≤ X → 0 ≤ op X

namespace Actor

/-- Act on the left tensor factor (eq:finalbatch). -/
def left (κ : Type) [Fintype κ] [DecidableEq κ] : Actor ι (ι × κ) where
  op := {
    toFun := fun X => X ⊗ₖ (1 : Op κ)
    map_one' := one_kronecker_one
    map_zero' := zero_kronecker _
    map_add' := fun X Y => add_kronecker X Y _
    map_mul' := fun X Y => by rw [← mul_kronecker_mul,Matrix.one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        smul_kronecker,one_kronecker_one] }
  positive h := (h.posSemidef.kronecker PosSemidef.one).nonneg

/-- Act on the right tensor factor (eq:finalbatch). -/
def right (ι : Type) [Fintype ι] [DecidableEq ι] : Actor κ (ι × κ) where
  op := {
    toFun := fun X => (1 : Op ι) ⊗ₖ X
    map_one' := one_kronecker_one
    map_zero' := kronecker_zero _
    map_add' := fun X Y => kronecker_add _ X Y
    map_mul' := fun X Y => by rw [← mul_kronecker_mul,Matrix.one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        kronecker_smul,one_kronecker_one] }
  positive h := (PosSemidef.one.kronecker h.posSemidef).nonneg
variable (l : Actor ι τ) (r : Actor κ τ)

/-- Require the images of two actions to commute (eq:finalbatch). -/
def Opposite := ∀ X Y, Commute (l.op X) (r.op Y)

/-- The two tensor factor actions commute (eq:finalbatch). -/
theorem apart : Opposite (left (ι:=ι) κ) (right (κ:=κ) ι) := by
  intro X Y
  change (X ⊗ₖ (1 : Op κ))*((1 : Op ι) ⊗ₖ Y) = ((1 : Op ι) ⊗ₖ Y)*(X ⊗ₖ (1 : Op κ))
  simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Transport a projective measurement through the action (eq:finalbatch). -/
def pvm (P : Projectors A ι) : Projectors A τ where
  E a := l.op (P.E a)
  pos a := l.positive (P.pos a)
  sum := by rw [← map_sum,P.sum,map_one]
  proj a := by rw [← map_mul,P.proj]

/-- Transport the entire family of line measurements (eq:finalbatch). -/
def reader (S : Scan F ι) : Scan F τ where
  lines := S.lines
  P z w := l.pvm (S.P z w)

/-- The action commutes with finite matrix averages (eq:finalbatch). -/
lemma mix_op (p : Draw A) (X : A → Op ι) :
    mix p.w (fun a => l.op (X a)) = l.op (mix p.w X) := by
  simp only [mix,map_sum,map_smul]

end Actor
end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:finalbatch. Pinching, the
local mean and the geometric inverse commute with tensor extension. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
namespace Actor
variable (l : Actor ι τ) (r : Actor κ τ) (S : Scan F ι) (H : Scan F κ)
  (X : Op ι)

/-- Transporting to opposite factors yields commuting line measurements (eq:finalbatch). -/
lemma opposed (h : Opposite l r) : Oppose (l.reader S) (r.reader H) :=
  fun _ _ _ _ _ _ => (h _ _).symm

/-- A report on the opposite factor commutes with each line outcome (eq:finalbatch). -/
lemma remote (h : Opposite l r) (Q : Projectors Digest κ) :
    (l.reader S).free (r.pvm Q) := fun _ _ _ _ => (h _ _).symm

/-- The action preserves the averaged point measurement (eq:finalbatch). -/
lemma mean_op (z : Point F) (a : F) :
    ((l.reader S).M z).E a = l.op ((S.M z).E a) :=
  l.mix_op (S.lines z) fun w => (S.P z w).E a

/-- The action intertwines pinching by the corresponding projectors (eq:finalbatch). -/
lemma pinch_op (P : Projectors A ι) :
    HS.pinch (l.pvm P) (l.op X) = l.op (HS.pinch P X) := by
  simp only [HS.pinch,pvm,map_sum,map_mul]
variable [Field F]

/-- The action preserves the primary variance (eq:finalbatch). -/
lemma var_op :
    variance (primary (l.reader S)) = l.op (variance (primary S)) := by
  simp only [variance,primary,mean_op,← map_pow,← map_sum,mix_op,map_sub,map_one]

/-- Line pinching commutes with passage to the joint system (eq:finalbatch). -/
lemma D_op :
    D (l.reader S) (l.op X) = l.op (D S X) := by
  unfold D
  change (mix _ (fun z => mix (S.lines z).w fun w => HS.pinch (l.pvm (S.P z w)) _)) = _
  simp only [pinch_op,mix_op]

/-- The mean channel commutes with passage to the joint system (eq:finalbatch). -/
lemma L_op : L (l.reader S) (l.op X) = l.op (L S X) := by
  simp only [L,mean_op,← map_mul,← map_sum,mix_op]

/-- The action preserves the original leakage operator (eq:finalbatch). -/
lemma loss_op :
    lossOp (l.reader S) = l.op (lossOp S) := by
  unfold lossOp
  have e (z w y) : errorOp ((l.reader S).P z w) ((l.reader S).M y) =
      l.op (errorOp (S.P z w) (S.M y)) := by
    simp only [errorOp,mean_op]
    change 1 - ∑ a, (HS.pinch (l.pvm (S.P z w)) (l.op ((S.M y).E a)))^2 = _
    simp only [pinch_op,map_sub,map_one,map_sum,map_pow]
  simp only [e,mix_op]
  rfl

/-- The action intertwines the geometric averages (eq:finalbatch). -/
lemma geo_op :
    geo (l.reader S) (l.op X) = l.op (geo S X) := by
  apply step_inj (l.reader S)
  rw [step_geo,step_eq,L_op,← map_smul l.op Fee.α,← map_sub,← step_eq,step_geo,map_smul]

/-- The action preserves the spent effect (eq:finalbatch). -/
lemma spent_op : spent (l.reader S) = l.op (spent S) := by
  rw [spent,loss_op,← map_one l.op,← map_sub,geo_op,spent,map_sub l.op]

end Actor
end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costprices.tex, local comparisons. Interpret
normalized agreement operators as the actual two-player events. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
open MIPStar.Connes.Dinur.BridgeJoin
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable (P : Projectors A ι) (Q : Projectors B κ) [DecidableEq F]
  (f : A → F) (g : B → F)

/-- The product of the two local actions gives the tensor pairing (sec:prices). -/
lemma apart_pair (X : Op ι) (Y : Op κ) :
    ip v (((AL).op X * (BR).op Y) *ᵥ v) = pair v X Y := by
  change ip v (((X ⊗ₖ (1:Op κ))*((1:Op ι) ⊗ₖ Y)) *ᵥ v) = _
  rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]; rfl

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex and costenergy.tex. The QStrategy
line measurements give the primary scan by deterministic coarsening. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "Pts" => (Draw.uniform (Point F))

/-- Build the primary point readout by evaluating a line answer (sec:label). -/
def scan : Scan F ι where
  lines := e.lines
  P z w := HS.coarse (M.line w) (e.scalar z)

/-- Ordinary loss operator on the joint system (sec:label). -/
def mainLoss := ordinary ((AL).reader (scan e M)) ((BR).reader (scan e N))

omit [Field F] [DecidableEq F] in
/-- Pairing the point means averages over independent private lines (sec:label). -/
lemma mean_pair (S : Scan F ι) (H : Scan F κ) (x : Point F) (a : F) :
    pair v ((S.M x).E a) ((H.M x).E a) = (S.lines x).E fun w => (H.lines x).E fun t =>
    pair v ((S.P x w).E a) ((H.P x t).E a) := by
  unfold Scan.M Leakage.avg
  simp only [pair_mix_l]
  simp only [pair_mix_r,Draw.E]

/-- The ordinary loss form equals the actual point disagreement (sec:label). -/
theorem primary_score :
    ip v (mainLoss e M N *ᵥ v) = e.rawP M N v := by
  rw [mainLoss,ordinary,sub_mulVec,one_mulVec,ip_sub_r,ip_self,valueOp,m_ip]
  have h : N₂ v = (Pts).E (fun _ => N₂ v) := ((Pts).const _).symm
  rw [h,← Draw.sub]
  refine Draw.cong _ fun x => ?_
  simp only [sum_mulVec,ip_sum_r,primary,Actor.mean_op,apart_pair,mean_pair,← Draw.sum]
  change N₂ v - (e.lines x).E (fun w => (e.lines x).E (fun t =>
    ∑ a, pair v (((scan e M).P x w).E a) (((scan e N).P x t).E a))) = _
  rw [← (e.lines x).const (N₂ v),← Draw.sub]
  refine Draw.cong _ fun w => ?_
  rw [← (e.lines x).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun t => mismatch v (M.line w) (N.line t) (e.scalar x) (e.scalar x)

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex. Match the batch price with
the line versus twelve-digest disagreement in the actual protocol. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Disagreement when the first player receives the line and the second a batch (sec:weighted). -/
def rawBatch := (e.batches.product (U₁₂)).E fun z =>
  (e.lines (e.atSlot z.1 z.2)).E fun w =>
    event v (M.line w) (N.batch z.1) (e.bad z.1 z.2)

/-- Read a single report slot after transport to the right factor (sec:weighted). -/
lemma remote_slot (Q : Projectors Digest κ) (i : Fin 12) (a : Seven) :
    (slotView ((BR).pvm Q) i).E a = (BR).op ((slotView Q i).E a) := by
  simp only [slotView,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Actor.pvm,map_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp

omit [Field F] in
/-- Match one slot score to the line against digest disagreement (sec:weighted). -/
lemma one_batch (t : Batch F) (i : Fin 12) :
    N₂ v - ip v ((score ((AL).reader (scan e M)) (e.atSlot t i) (e.compress t i)
      (slotView ((BR).pvm (N.batch t)) i)) *ᵥ v) =
    (e.lines (e.atSlot t i)).E fun w => event v (M.line w) (N.batch t) (e.bad t i) := by
  simp only [score,sum_mulVec,ip_sum_r,Actor.mean_op,remote_slot,apart_pair]
  let z := e.atSlot t i
  have h (x : Point F) (a : F) (Y : Op κ) : pair v (((scan e M).M x).E a) Y =
      (e.lines x).E fun w => pair v (((scan e M).P x w).E a) Y := by
    simp only [Scan.M,Leakage.avg,pair_mix_l,Draw.E]; rfl
  simp only [h,← Draw.sum]
  rw [← (e.lines z).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun w => hashed_mismatch v (M.line w) (N.batch t) (e.scalar z)
    (e.compress t i) (fun d => d i)
open BatchView
variable (b : Codes.Bundle F) (s : Fin 17 ↪ F)

/-- The mean batch failure form equals the oriented disagreement (sec:weighted). -/
theorem batch_score :
    ip v ((((AL).reader (scan (b.geometry s) M)).miss b
      (fun t => (BR).pvm (N.batch t))) *ᵥ v) = rawBatch v (b.geometry s) M N := by
  rw [actual,sub_mulVec,one_mulVec,ip_sub_r,ip_self,m_ip,
    ← (draw b).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun a => one_batch v (b.geometry s) M N a.1 a.2

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex and costweighted.tex, eq:finalbatch. Trace on the reduced density
is the unnormalized form of the local operator. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open HS Decoder

/-- Evaluate a left local operator using the reduced density (eq:finalbatch). -/
lemma left_form (X : Op ι) :
    ip v ((AL).op X *ᵥ v) = tr (X*density v) := by
  change ip (flat (rect v)) (flat (rect ((X ⊗ₖ (1:Op κ)) *ᵥ v))) = _
  rw [flat_dot,dot,rect_mul,transpose_one,Matrix.mul_one,rotate,density,Matrix.mul_assoc]

/-- Evaluate a right local operator using the reversed vector (eq:finalbatch). -/
lemma right_form (Y : Op κ) :
    ip v ((BR).op Y *ᵥ v) = tr (Y*density (reverse v)) := by
  change ip (flat (rect v)) (flat (rect (((1:Op ι) ⊗ₖ Y) *ᵥ v))) =
    tr (Y*((rect v)ᵀ * (rect v)ᴴᵀ))
  rw [flat_dot,dot,rect_mul,Matrix.one_mul,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,← Matrix.transpose_transpose Y,
    ← Matrix.transpose_mul,Matrix.transpose_transpose,HS.tr,HS.tr,trace_transpose]

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex and costweighted.tex, eq:finalbatch. Average over the two possible
choices of player receiving the line question. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
open Decoder Fee

/-- Ordinary disagreement is invariant under exchanging the players (eq:finalbatch). -/
theorem turnP :
    e.rawP N M (reverse v) = e.rawP M N v := by
  refine Draw.cong _ fun x => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  rw [← reversed_event (M.line w) (N.line t) v]
  simp only [ne_comm]

omit [Field F] [DecidableEq F] in
/-- The two oriented batch disagreements sum to twice the game average (eq:finalbatch). -/
theorem turnJ :
    rawBatch v e M N + rawBatch (reverse v) e N M = 2 * e.rawJ M N v := by
  unfold rawBatch Geometry.rawJ
  rw [← Draw.add,← Draw.scale]
  refine Draw.cong _ fun x => ?_
  rw [← Draw.add,← Draw.scale]
  refine Draw.cong _ fun w => ?_
  have a := reversed_event (M.batch x.1) (N.line w) v
    (fun a b => e.bad x.1 x.2 b a)
  rw [a]; ring
variable (S : Scan F ι)

/-- Primary variance against the input density (eq:finalbatch). -/
def inputV := HS.tr (variance (primary S)*density v)

/-- Primary variance against the propagated density (eq:finalbatch). -/
def midV := HS.tr (variance (primary S)*tau S (density v))

/-- Original leakage against the propagated density (eq:finalbatch). -/
def midM := HS.tr (lossOp S*tau S (density v))
variable (b : Codes.Bundle F) (s : Fin 17 ↪ F)
local notation "E₀" => b.geometry s

/-- Apply the joint price to the actual losses in one orientation (eq:finalbatch). -/
theorem oriented (k : Masks F) (h : k.Fits b) :
    midM v (scan (E₀) M) + Fee.d*midV v (scan (E₀) M) +
      credit*inputV (reverse v) (scan (E₀) N) ≤
    2*qP*(E₀).rawP M N v + qJ*rawBatch v (E₀) M N := by
  have a := to_forms (final_batch ((AL).reader (scan (E₀) M)) ((BR).reader (scan (E₀) N))
    b (fun t => (BR).pvm (N.batch t)) k h (Actor.opposed _ _ _ _ Actor.apart)
      (fun t => Actor.remote _ _ _ Actor.apart (N.batch t))) v
  rw [Actor.spent_op,Actor.D_op,left_form,spent_trace,sub_mulVec,
    add_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,ip_sub_r,ip_add_r,
    ip_smul_r,ip_smul_r,ip_smul_r,Actor.var_op,right_form,batch_score] at a
  unfold midM midV inputV
  apply le_sub_iff_add_le.mp
  rw [← primary_score]
  exact a

end Channel
end MIPStar.GapFormal.Dim17
end

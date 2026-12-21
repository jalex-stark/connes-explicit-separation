import Connes.GapFormal.LiftChannel

/-! Dinur/paper/costprices.tex, local comparisons. Interpret
normalized agreement operators as the actual two-player events (sec:prices). -/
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

section
open MIPStar.Connes.Dinur.BridgeJoin

variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable (P : Projectors A ι) (Q : Projectors B κ) [DecidableEq F]
  (f : A → F) (g : B → F)

/-- The product of the two local actions gives the tensor pairing. -/
lemma apart_pair (X : Op ι) (Y : Op κ) :
    ip v (((AL).op X * (BR).op Y) *ᵥ v) = pair v X Y := by
  change ip v (((X ⊗ₖ (1:Op κ))*((1:Op ι) ⊗ₖ Y)) *ᵥ v) = _
  rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]; rfl

omit [Fintype F] in
/-- The complement of the matching mass is the mismatch event. -/
lemma wrong_measure :
    N₂ v - (∑ a, ∑ b, if f a = g b then pair v (P.E a) (Q.E b) else 0) =
    event v P Q (fun x y => decide (f x ≠ g y)) := by
  have e : ∑ a, ∑ b, pair v (P.E a) (Q.E b) = N₂ v := by
    simp only [← pair_sum_r,← pair_sum_l,P.sum,Q.sum,pair_one]
  rw [← e,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : f a = g b <;> simp [h]

/-- Express a mapped mismatch by comparison of coarse measurements. -/
lemma mismatch :
    N₂ v - (∑ c, pair v ((HS.coarse P f).E c) ((HS.coarse Q g).E c)) =
    event v P Q (fun x y => decide (f x ≠ g y)) := by
  exact congrArg (N₂ v - ·) (group_match v P.E Q.E f g) |>.trans (wrong_measure v P Q f g)

/-- Match the hashed comparison to the corresponding mismatch predicate. -/
lemma hashed_mismatch (k : FunctionSet F) (t : B → Seven) :
    N₂ v - (∑ c, pair v ((HS.coarse P f).E c) ((HS.coarse Q t).E (k c))) =
    event v P Q (fun x y => decide (k (f x) ≠ t y)) := by
  rw [← wrong_measure v P Q (fun x => k (f x)) t]
  apply congrArg (N₂ v - ·)
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,pair_sum_l]
  simp only [pair_sum_r]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (f a)]
  · by_cases e : k (f a) = t b <;> simp [e,eq_comm,pair]
  · intro c _ ne; simp [Ne.symm ne,pair]
  · simp

end

/-! Dinur/paper/costdecode.tex and costenergy.tex. The QStrategy
line measurements give the primary scan by deterministic coarsening (sec:label). -/
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "Pts" => (Draw.uniform (Point F))
local notation "U₁₂" => (Draw.uniform (Fin 12))

section

/-- Build the primary point readout by evaluating a line answer. -/
def scan : Scan F ι where
  lines := e.lines
  P z w := HS.coarse (M.line w) (e.scalar z)

/-- Ordinary loss operator on the joint system. -/
def mainLoss := ordinary ((AL).reader (scan e M)) ((BR).reader (scan e N))

omit [Field F] [DecidableEq F] in
/-- Pairing the point means averages over independent private lines. -/
lemma mean_pair (S : Scan F ι) (H : Scan F κ) (x : Point F) (a : F) :
    pair v ((S.M x).E a) ((H.M x).E a) = (S.lines x).E fun w => (H.lines x).E fun t =>
    pair v ((S.P x w).E a) ((H.P x t).E a) := by
  unfold Scan.M Leakage.avg
  simp only [pair_mix_l]
  simp only [pair_mix_r,Draw.E]

/-- The ordinary loss form equals the actual point disagreement. -/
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

end

/-! Dinur/paper/costweighted.tex. Match the batch price with
the line versus twelve-digest disagreement in the actual protocol (sec:weighted). -/

/-- Disagreement when the first player receives the line and the second a batch. -/
def rawBatch := (e.batches.product (U₁₂)).E fun z =>
  (e.lines (e.atSlot z.1 z.2)).E fun w =>
    event v (M.line w) (N.batch z.1) (e.bad z.1 z.2)

/-- Read a single report slot after transport to the right factor. -/
lemma remote_slot (Q : Projectors Digest κ) (i : Fin 12) (a : Seven) :
    (slotView ((BR).pvm Q) i).E a = (BR).op ((slotView Q i).E a) := by
  simp only [slotView,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Actor.pvm,map_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp

omit [Field F] in
/-- Match one slot score to the line against digest disagreement. -/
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
variable (b : Codes.Bundle F) (s : Fin 18 ↪ F)

/-- The mean batch failure form equals the oriented disagreement. -/
theorem batch_score :
    ip v ((((AL).reader (scan (b.geometry s) M)).miss b
      (fun t => (BR).pvm (N.batch t))) *ᵥ v) = rawBatch v (b.geometry s) M N := by
  rw [actual,sub_mulVec,one_mulVec,ip_sub_r,ip_self,m_ip,
    ← (draw b).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun a => one_batch v (b.geometry s) M N a.1 a.2

end

/-! Dinur/paper/costbatch.tex and costweighted.tex, eq:finalbatch. Trace on the reduced density
is the unnormalized form of the local operator. -/
section
open HS Decoder

/-- Unnormalized reduced density on the first tensor factor. -/
def density := rect v*(rect v)ᴴ

omit [DecidableEq ι] [DecidableEq κ] in
/-- The reduced density is positive. -/
lemma density_pos : 0 ≤ density v := gram_star_nn _

/-- Evaluate a left local operator using the reduced density. -/
lemma left_form (X : Op ι) :
    ip v ((AL).op X *ᵥ v) = tr (X*density v) := by
  change ip (flat (rect v)) (flat (rect ((X ⊗ₖ (1:Op κ)) *ᵥ v))) = _
  rw [flat_dot,dot,rect_mul,transpose_one,Matrix.mul_one,rotate,density,Matrix.mul_assoc]

/-- Evaluate a right local operator using the reversed vector. -/
lemma right_form (Y : Op κ) :
    ip v ((BR).op Y *ᵥ v) = tr (Y*density (reverse v)) := by
  change ip (flat (rect v)) (flat (rect (((1:Op ι) ⊗ₖ Y) *ᵥ v))) =
    tr (Y*((rect v)ᵀ * (rect v)ᴴᵀ))
  rw [flat_dot,dot,rect_mul,Matrix.one_mul,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,← Matrix.transpose_transpose Y,
    ← Matrix.transpose_mul,Matrix.transpose_transpose,HS.tr,HS.tr,trace_transpose]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Trace of the reduced density is the squared norm. -/
lemma mass : tr (density v) = N₂ v := by
  rw [density,rotate]
  exact rect_sq v

end

/-! Average over the two possible
choices of player receiving the line question. -/
variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "Pts" => (Draw.uniform (Point F))
local notation "U₁₂" => (Draw.uniform (Fin 12))

section
open Decoder Fee

/-- Ordinary disagreement is invariant under exchanging the players. -/
theorem turnP :
    e.rawP N M (reverse v) = e.rawP M N v := by
  refine Draw.cong _ fun x => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun w => Draw.cong _ fun t => ?_
  rw [← reversed_event (M.line w) (N.line t) v]
  simp only [ne_comm]

omit [Field F] [DecidableEq F] in
/-- The two oriented batch disagreements sum to twice the game average. -/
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

/-- Primary variance against the input density. -/
def inputV := HS.tr (variance (primary S)*density v)
/-- Primary variance against the propagated density. -/
def midV := HS.tr (variance (primary S)*tau S (density v))
/-- Original leakage against the propagated density. -/
def midM := HS.tr (lossOp S*tau S (density v))

variable (b : Codes.Bundle F) (s : Fin 18 ↪ F)
local notation "E₀" => b.geometry s

/-- Apply the joint price to the actual losses in one orientation. -/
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

end

/-! Dinur/paper/costdecode.tex sec:label. Independent directions
split twice the ordinary loss into two variances and a mean discrepancy. -/
section
variable (S : Scan F ι) (H : Scan F κ)

/-- Mean squared difference between the two players' point effects. -/
def meanGap := mix (Pts).w (fun z => ∑ a,
    ((AL).op ((S.M z).E a) - (BR).op ((H.M z).E a))^2)

omit [DecidableEq F] in
/-- The mean squared difference is positive. -/
lemma meanGap_pos : 0 ≤ meanGap S H := by
  apply mix_nn (Pts).pos
  intro z
  refine sum_nonneg fun a _ => sq_pos ?_
  rw [conjTranspose_sub,
    ((AL).positive (((S.M z).posSemidef a).nonneg)).posSemidef.isHermitian.eq,
    ((BR).positive (((H.M z).posSemidef a).nonneg)).posSemidef.isHermitian.eq]

/-- Expand a squared difference of commuting local effects. -/
lemma split_one (X : Op ι) (Y : Op κ) :
    ((AL).op X - (BR).op Y)^2 =
    ((AL).op X)^2 + ((BR).op Y)^2 - (2:ℝ) • ((AL).op X*(BR).op Y) := by
  rw [pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(Actor.apart X Y).eq,
    pow_two,pow_two]
  module

omit [DecidableEq F] in
/-- Split twice the failure operator into a discrepancy and two variances. -/
theorem variance_identity :
    meanGap S H + (AL).op (variance (primary S)) + (BR).op (variance (primary H)) =
    (2:ℝ) • ordinary ((AL).reader S) ((BR).reader H) := by
  rw [← Actor.var_op,← Actor.var_op]
  simp only [meanGap,split_one,variance,primary,Actor.mean_op,ordinary,valueOp,
    sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,m_sub,m_add,m_scale]
  module

/-- Evaluate the discrepancy on the input vector. -/
def gapCost := ip v (meanGap S H *ᵥ v)

/-- Split twice the ordinary disagreement into the discrepancy and two input variances. -/
theorem discrepancy :
    gapCost v (scan e M) (scan e N) + inputV v (scan e M) +
      inputV (Decoder.reverse v) (scan e N) = 2*e.rawP M N v := by
  have g := congrArg (fun Z : Op (ι × κ) => ip v (Z *ᵥ v))
    (variance_identity (scan e M) (scan e N))
  simp only [add_mulVec,ip_add_r,left_form,right_form,smul_mulVec,ip_smul_r] at g
  rw [← primary_score]
  exact g

end

/-! Dinur/paper/costweighted.tex eq:finalbatch. The coefficient
Fee.qJ is for rawJ. In terms of d_J² it is divided by two. -/
open Decoder Fee

/-- Average input variance over the two orientations. -/
def vBar := (inputV v (scan e M)+inputV (reverse v) (scan e N))/2
/-- Average propagated variance over the two orientations. -/
def cBar := (midV v (scan e M)+midV (reverse v) (scan e N))/2
/-- Average propagated leakage over the two orientations. -/
def mBar := (midM v (scan e M)+midM (reverse v) (scan e N))/2

/-- Ordinary disagreement bounds the mean input variance. -/
theorem variance_cap : vBar v e M N ≤ e.rawP M N v := by
  have a := to_forms (meanGap_pos (scan e M) (scan e N)) v
  simp only [zero_mulVec,show ip v 0 = 0 by simp [ip]] at a
  change 0 ≤ gapCost v (scan e M) (scan e N) at a
  unfold vBar
  linarith only [a,discrepancy v e M N]

variable (b : Codes.Bundle F) (s : Fin 18 ↪ F)
local notation "E₀" => b.geometry s

/-- Average the two price inequalities in the squared distance convention. -/
theorem averaged_price (k : Masks F) (h : k.Fits b) :
    mBar v (E₀) M N + Fee.d*cBar v (E₀) M N + credit*vBar v (E₀) M N ≤
    qP*(2*(E₀).rawP M N v) + (qJ/2)*(2*(E₀).rawJ M N v) := by
  have a := oriented v M N b s k h
  have c := oriented (reverse v) N M b s k h
  rw [turnP,show reverse (reverse v) = v from rfl] at c
  rw [← turnJ]
  unfold mBar cBar vBar
  linarith only [a,c]

end Channel
end MIPStar.GapFormal.ScalePrice

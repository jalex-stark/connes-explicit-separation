import Connes.GapFormal.TwoOrientations

/-! Dinur/paper/costdecode.tex sec:label. Independent directions
split twice the ordinary loss into two variances and a mean discrepancy. -/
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
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
local notation "Pts" => (Draw.uniform (Point F))
local notation "U₁₂" => (Draw.uniform (Fin 12))

variable (S : Scan F ι) (H : Scan F κ)

/-- Mean squared difference between the two players' point effects (sec:label). -/
def meanGap := mix (Pts).w (fun z => ∑ a,
    ((AL).op ((S.M z).E a) - (BR).op ((H.M z).E a))^2)

omit [DecidableEq F] in
/-- The mean squared difference is positive (sec:label). -/
lemma meanGap_pos : 0 ≤ meanGap S H := by
  apply mix_nn (Pts).pos
  intro z
  refine sum_nonneg fun a _ => sq_pos ?_
  rw [conjTranspose_sub,
    ((AL).positive (((S.M z).posSemidef a).nonneg)).posSemidef.isHermitian.eq,
    ((BR).positive (((H.M z).posSemidef a).nonneg)).posSemidef.isHermitian.eq]

/-- Expand a squared difference of commuting local effects (sec:label). -/
lemma split_one (X : Op ι) (Y : Op κ) :
    ((AL).op X - (BR).op Y)^2 =
    ((AL).op X)^2 + ((BR).op Y)^2 - (2:ℝ) • ((AL).op X*(BR).op Y) := by
  rw [pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,(Actor.apart X Y).eq,
    pow_two,pow_two]
  module

omit [DecidableEq F] in
/-- Split twice the failure operator into a discrepancy and two variances (sec:label). -/
theorem variance_identity :
    meanGap S H + (AL).op (variance (primary S)) + (BR).op (variance (primary H)) =
    (2:ℝ) • ordinary ((AL).reader S) ((BR).reader H) := by
  rw [← Actor.var_op,← Actor.var_op]
  simp only [meanGap,split_one,variance,primary,Actor.mean_op,ordinary,valueOp,
    sum_sub_distrib,sum_add_distrib,← Finset.smul_sum,m_sub,m_add,m_scale]
  module

/-- Evaluate the discrepancy on the input vector (sec:label). -/
def gapCost := ip v (meanGap S H *ᵥ v)

/-- Split twice the ordinary disagreement into the discrepancy and two input variances
(sec:label). -/
theorem discrepancy :
    gapCost v (scan e M) (scan e N) + inputV v (scan e M) +
      inputV (Decoder.reverse v) (scan e N) = 2*e.rawP M N v := by
  have g := congrArg (fun Z : Op (ι × κ) => ip v (Z *ᵥ v))
    (variance_identity (scan e M) (scan e N))
  simp only [add_mulVec,ip_add_r,left_form,right_form,smul_mulVec,ip_smul_r] at g
  rw [← primary_score]
  exact g

#print axioms meanGap_pos
#print axioms variance_identity
#print axioms discrepancy
end Channel
end MIPStar.GapFormal.ScalePrice

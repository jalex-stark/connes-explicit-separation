import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costdecode.tex sec:label. Independent directions
split twice the ordinary loss into two variances and a mean discrepancy. -/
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
local notation "Pts" => (Draw.uniform (Point F))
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

end Channel
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costweighted.tex eq:finalbatch. The coefficient
Fee.qJ is for rawJ. In terms of d_J² it is divided by two. -/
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
variable [Field F] [DecidableEq F] (e : Geometry F)
  (M : Instruments F ι) (N : Instruments F κ)
open Decoder Fee

/-- Average input variance over the two orientations (eq:finalbatch). -/
def vBar := (inputV v (scan e M)+inputV (reverse v) (scan e N))/2

/-- Average propagated variance over the two orientations (eq:finalbatch). -/
def cBar := (midV v (scan e M)+midV (reverse v) (scan e N))/2

/-- Average propagated leakage over the two orientations (eq:finalbatch). -/
def mBar := (midM v (scan e M)+midM (reverse v) (scan e N))/2

/-- Ordinary disagreement bounds the mean input variance (eq:finalbatch). -/
theorem variance_cap : vBar v e M N ≤ e.rawP M N v := by
  have a := to_forms (meanGap_pos (scan e M) (scan e N)) v
  simp only [zero_mulVec,show ip v 0 = 0 by simp [ip]] at a
  change 0 ≤ gapCost v (scan e M) (scan e N) at a
  unfold vBar
  linarith only [a,discrepancy v e M N]
variable (b : Codes.Bundle F) (s : Fin 17 ↪ F)
local notation "E₀" => b.geometry s

/-- Average the two price inequalities in the squared distance convention (eq:finalbatch). -/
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
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex, the fallback version of sec:label.
The prediction map is supplied by the legal line alphabet later. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] (S : Scan F ι) (f : A → Point F → F)
local notation "Pts" => (Draw.uniform (Point F))

/-- Point effect matching the prediction of a candidate label (sec:label). -/
def matchAt (a : A) (z : Point F) := (S.M z).E (f a z)

/-- Average prediction effect of a label (sec:label). -/
def prediction (a : A) := mix (Pts).w (matchAt S f a)

/-- Failure effect of the label prediction (sec:label). -/
def missLabel (a : A) := 1 - prediction S f a

/-- The auxiliary outcome earns one half of the identity (sec:label). -/
def reward : Option A → Op ι
  | none => (1/2:ℝ) • 1
  | some a => prediction S f a

omit [Fintype A] in
/-- Every prediction effect is positive (sec:label). -/
lemma prediction_pos (a : A) : 0 ≤ prediction S f a :=
  mix_nn (Pts).pos _ fun z => mean_pos S z (f a z)

omit [Fintype A] in
/-- Every prediction effect is bounded by the identity (sec:label). -/
lemma prediction_cap (a : A) : prediction S f a ≤ 1 :=
  (m_mono (Pts) (R:=matchAt S f a) (S:=fun _ => (1:Op ι))
    fun z => mean_le S z (f a z)).trans_eq (m_const _ _)

/-- Optimal measurement and dual for prediction with a fallback (sec:label). -/
structure Player extends Optimize.Solution (reward S f)

namespace Player
variable {S f} (m : Player S f)

/-- Effect assigned to the fallback outcome (sec:label). -/
def T₀ := m.T.E none

/-- Effect assigned to a particular label (sec:label). -/
def T₁ (a : A) := m.T.E (some a)

/-- Total effect of all ordinary labels (sec:label). -/
def P := 1 - m.T₀

/-- Complement of the dual operator (sec:label). -/
def H := 1 - m.Z

/-- Success contribution of a label weighted by the dual (sec:label). -/
def success (a : A) := m.Z*m.T₁ a*m.Z

/-- Sum of the label success contributions (sec:label). -/
def good := ∑ a, m.success a

/-- Complement of the total success (sec:label). -/
def failure := 1 - m.good

/-- The fallback forces the dual above half the identity (sec:label). -/
lemma fallback : (1/2:ℝ) • (1:Op ι) ≤ m.Z := m.lower none

/-- The dual is positive (sec:label). -/
lemma Z_pos : 0 ≤ m.Z := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one).trans m.fallback

/-- The dual is Hermitian (sec:label). -/
lemma Z_herm : m.Zᴴ = m.Z := m.Z_pos.posSemidef.isHermitian.eq

/-- The fallback effect is positive (sec:label). -/
lemma t0_pos : 0 ≤ m.T₀ := (m.T.posSemidef _).nonneg

/-- The effect for each label is positive (sec:label). -/
lemma t1_pos (a : A) : 0 ≤ m.T₁ a := (m.T.posSemidef _).nonneg

/-- The sum over labels is the complement of the fallback effect (sec:label). -/
lemma sumT : ∑ a, m.T₁ a = m.P := by
  have h := m.T.sum_eq_one
  rw [Fintype.sum_option,add_comm,← eq_sub_iff_add_eq] at h
  exact h

/-- The total label effect is positive (sec:label). -/
lemma P_pos : 0 ≤ m.P := m.sumT ▸ sum_nonneg fun a _ => m.t1_pos a

/-- The total label effect is at most the identity (sec:label). -/
lemma P_le : m.P ≤ 1 := sub_le_self _ m.t0_pos

/-- On the fallback effect the dual acts as half the identity (sec:label). -/
lemma fallback_action : m.T₀*m.Z = (1/2:ℝ) • m.T₀ := by
  have h := m.toSolution.full none
  rw [reward,Matrix.mul_smul,Matrix.mul_one] at h
  exact h

/-- On a label square root the dual acts as the prediction (sec:label). -/
lemma label_action (a : A) :
    root (m.t1_pos a)*m.Z = root (m.t1_pos a)*prediction S f a := m.slack (some a)

/-- Write each success contribution using the prediction on both sides (sec:label). -/
lemma success_action (a : A) :
    m.success a = prediction S f a*m.T₁ a*prediction S f a := by
  have h : m.T₁ a*m.Z = m.T₁ a*prediction S f a := m.toSolution.full (some a)
  have k := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,m.Z_herm,(m.t1_pos a).posSemidef.isHermitian.eq,
    (prediction_pos S f a).posSemidef.isHermitian.eq] at k
  rw [success,k,Matrix.mul_assoc,h,Matrix.mul_assoc]

end Player
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex sec:label, completion of the
successful decoder effects. The discarded mass pays for C. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

/-- Each success contribution is positive (sec:label). -/
lemma success_pos (a : A) : 0 ≤ m.success a := self_nn (m.t1_pos a) m.Z_herm

/-- Total success is positive (sec:label). -/
lemma good_pos : 0 ≤ m.good := sum_nonneg fun a _ => m.success_pos a

/-- The successful effects leave room for the full primary variance (sec:label). -/
theorem good_cap : m.good ≤ 1 - Channel.variance (primary S) := by
  rw [Channel.variance,sub_sub_cancel]
  unfold good
  refine le_trans (b:=∑ a, mix (Pts).w fun z =>
    matchAt S f a z * m.T₁ a * matchAt S f a z) ?_ ?_
  · refine sum_le_sum fun a _ => ?_
    rw [m.success_action]
    exact weighted_jensen _ (matchAt S f a) (fun z => mean_star S z (f a z)) (m.t1_pos a)
  rw [← m_sum]
  refine m_mono _ fun z => ?_
  exact discard m.T₁ m.t1_pos (m.sumT.le.trans m.P_le)
    (S.M z).E (mean_star S z) (fun a => f a z)

/-- The primary variance is positive (sec:label). -/
lemma primary_pos (S : Scan F ι) : 0 ≤ Channel.variance (primary S) :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ (mean_sq S))

/-- Success is bounded by the identity (sec:label). -/
lemma good_le : m.good ≤ 1 := m.good_cap.trans (sub_le_self _ (primary_pos S))

/-- Physical failure is positive (sec:label). -/
lemma failure_pos : 0 ≤ m.failure := sub_nonneg.mpr m.good_le

/-- Write success as the sandwich of the total label effect by the dual (sec:label). -/
lemma good_eq : m.good = m.Z * m.P * m.Z := by
  rw [← m.sumT,Matrix.mul_sum,Matrix.sum_mul]
  rfl

/-- The dual also acts by one half to the left of the fallback (sec:label). -/
lemma left_action : m.Z*m.T₀ = (1/2:ℝ) • m.T₀ := by
  have h := congrArg Matrix.conjTranspose m.fallback_action
  simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,m.Z_herm,
    m.t0_pos.posSemidef.isHermitian.eq] using h

/-- Split the dual square into success and a quarter of the fallback (sec:label). -/
theorem square : m.Z^2 = m.good + (1/4:ℝ) • m.T₀ := by
  rw [good_eq,P,Matrix.mul_sub,Matrix.mul_one,left_action,Matrix.sub_mul,
    Matrix.smul_mul,fallback_action,pow_two]
  module

end Player
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex sec:label. The fallback can only
contribute on the one-half eigenspace, even for non-projective T. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
namespace Player
variable (m : Player S f)
open BridgeLift

/-- Difference of the dual and the fallback price (sec:label). -/
def diff := m.Z - (1/2:ℝ) • (1:Op ι)

/-- The fallback effect annihilates this difference (sec:label). -/
lemma kill : m.T₀ * m.diff = 0 := by
  rw [diff,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,m.fallback_action,sub_self]

/-- Bound the dual square after multiplying on both sides by the difference (sec:label). -/
lemma cap_diff : m.diff*m.Z^2*m.diff ≤ m.diff*1*m.diff := by
  have h : m.diffᴴ = m.diff := (sub_nonneg.mpr m.fallback).posSemidef.isHermitian.eq
  rw [m.square,Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul,m.kill,smul_zero,
    add_zero,← Matrix.mul_assoc]
  exact sandwich_le m.good_le h

/-- The fallback puts every dual eigenvalue above or at one half (sec:label). -/
lemma eigen_lower (i : ι) : 1/2 ≤ eig m.Z_pos i :=
  spectrum_lower _ _ m.fallback _

/-- Every dual eigenvalue is at most one (sec:label). -/
lemma eigen_upper (i : ι) : eig m.Z_pos i ≤ 1 := by
  let z := eig m.Z_pos
  let d := z - (1/2:ℝ) • (1:ι → ℝ)
  have p : act m.Z_pos (d*z^2*d) ≤ act m.Z_pos (d*1*d) := by
    simp only [d,z,map_mul,map_sub,map_pow,map_smul,map_one,act_eig]
    exact m.cap_diff
  have q := reflect_le _ _ _ p i
  change (z i-(1/2:ℝ)*1)*(z i)^2*(z i-1/2*1) ≤
    (z i-1/2*1)*1*(z i-1/2*1) at q
  change z i ≤ 1
  by_contra! e
  nlinarith only [q,mul_pos (show 0 < (z i-1/2)^2 by
    exact sq_pos_of_pos (by linarith)) (show 0 < (z i)^2-1 by nlinarith)]

/-- The dual is bounded by the identity (sec:label). -/
theorem Z_le : m.Z ≤ 1 := by
  simpa only [act_eig,map_one] using act_mono m.Z_pos
    (show eig m.Z_pos ≤ 1 from m.eigen_upper)

/-- The complement of the dual is positive (sec:label). -/
lemma H_pos : 0 ≤ m.H := sub_nonneg.mpr m.Z_le

/-- The complement is bounded by every label failure (sec:label). -/
lemma H_le (a : A) : m.H ≤ missLabel S f a := sub_le_sub_left (m.lower (some a)) _

end Player
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:larger. Split the functional
calculus by P and the fallback. Neither effect has to be projective. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
namespace Player
variable (m : Player S f)

/-- The fallback selects the value of a spectral function at one half (eq:larger). -/
lemma t0_fc (g : ℝ → ℝ) : m.T₀*fc m.Z_pos g = g (1/2) • m.T₀ :=
  fc_point _ _ m.fallback_action

/-- The same evaluation holds with the fallback on the right (eq:larger). -/
lemma fc_t0 (g : ℝ → ℝ) : fc m.Z_pos g*m.T₀ = g (1/2) • m.T₀ := by
  have e := congrArg Matrix.conjTranspose (m.t0_fc g)
  simpa only [conjTranspose_mul,fc_herm,m.t0_pos.posSemidef.isHermitian.eq,
    conjTranspose_smul,star_trivial] using e

/-- The full label effect commutes with functions of the dual (eq:larger). -/
lemma p_comm (g : ℝ → ℝ) : Commute m.P (fc m.Z_pos g) :=
  (Commute.one_left _).sub_left ((m.t0_fc g).trans (m.fc_t0 g).symm)

/-- Restrict a spectral function of the dual by the label effect (eq:larger). -/
def part (g : ℝ → ℝ) := m.P * fc m.Z_pos g

/-- Split a spectral function into its fallback and label parts (eq:larger). -/
lemma decomp (g : ℝ → ℝ) : g (1/2) • m.T₀ + m.part g = fc m.Z_pos g := by
  rw [part,P,Matrix.sub_mul,Matrix.one_mul,m.t0_fc,add_sub_cancel]

/-- The label part preserves order on the dual spectrum (eq:larger). -/
lemma part_le {g k : ℝ → ℝ} (e : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 → g z ≤ k z) :
    m.part g ≤ m.part k := by
  have h := ((m.p_comm k).sub_right (m.p_comm g)).mul_nonneg m.P_pos
    (sub_nonneg.mpr (fc_le _ fun i => e _ (m.eigen_lower i) (m.eigen_upper i)))
  rw [Matrix.mul_sub] at h
  exact sub_nonneg.mp h

/-- The label part of the dual square is success (eq:larger). -/
lemma part_good : m.part (id^2) = m.good := by
  have c : Commute m.P m.Z := by simpa only [fc_id] using m.p_comm id
  rw [part,map_pow,fc_id,pow_two,← Matrix.mul_assoc,c.eq,m.good_eq]

/-- Express the cubic success correction using the label part (eq:larger). -/
lemma part_H : m.part (id^2 * (1-id)) = m.good * m.H := by
  rw [← part_good,part,part,map_mul,map_sub,map_one,fc_id,← Matrix.mul_assoc]
  rfl

/-- Apply the larger retention branch on the label part (eq:larger). -/
def N := m.part retention

/-- Residual complementary to the retained effect (eq:larger). -/
def W := 1-m.N

/-- The constant one gives the full label effect (eq:larger). -/
lemma part_one : m.part 1 = m.P := by rw [part,map_one,Matrix.mul_one]

/-- The label part preserves subtraction (eq:larger). -/
lemma part_sub (g k : ℝ → ℝ) : m.part (g-k) = m.part g - m.part k := by
  rw [part,part,part,map_sub,Matrix.mul_sub]

/-- The label part preserves addition (eq:larger). -/
lemma part_add (g k : ℝ → ℝ) : m.part (g+k) = m.part g + m.part k := by
  rw [part,part,part,map_add,Matrix.mul_add]

/-- The label part respects real scaling (eq:larger). -/
lemma part_scale (r : ℝ) (g : ℝ → ℝ) : m.part (r • g) = r • m.part g := by
  rw [part,part,map_smul,Matrix.mul_smul]

/-- Retention dominates physical success (eq:larger). -/
lemma good_N : m.good ≤ m.N := by
  rw [← m.part_good]
  exact m.part_le fun _ h k => retain_lower h k

/-- Retention is bounded by the total label effect (eq:larger). -/
lemma N_P : m.N ≤ m.P := by
  rw [← m.part_one]
  exact m.part_le fun _ h k => (retain_cap h k).trans k

/-- Retention is positive (eq:larger). -/
lemma N_pos : 0 ≤ m.N := m.good_pos.trans m.good_N

/-- The residual dominates the fallback (eq:larger). -/
lemma t0_W : m.T₀ ≤ m.W := by
  have e := sub_le_sub_left m.N_P 1
  rwa [P,sub_sub_cancel] at e

/-- The residual is positive (eq:larger). -/
lemma W_pos : 0 ≤ m.W := m.t0_pos.trans m.t0_W

/-- The residual is bounded by physical failure (eq:larger). -/
lemma W_failure : m.W ≤ m.failure := sub_le_sub_left m.good_N _

/-- The residual is at most the identity (eq:larger). -/
lemma W_le : m.W ≤ 1 := sub_le_self _ m.N_pos

/-- The squared label part is bounded by the label part of the square (eq:larger). -/
lemma part_square (g : ℝ → ℝ) : (m.part g)^2 ≤ m.part (g^2) := by
  have hp := sq_contr m.P_pos m.P_le
  have h := (((m.p_comm g).symm.pow_left 2).symm.sub_left
    ((m.p_comm g).pow_left 2 |>.pow_right 2)).mul_nonneg
    (sub_nonneg.mpr hp) (Channel.sq_pos (fc_herm m.Z_pos g))
  rw [Matrix.sub_mul,sub_nonneg] at h
  rw [part,part,map_pow,(m.p_comm g).mul_pow]
  exact h

/-- Squared retention is bounded by physical success (eq:larger). -/
theorem N_square : m.N^2 ≤ m.good := by
  rw [← m.part_good]
  refine (m.part_square _).trans (m.part_le fun z l u => ?_)
  exact pow_le_pow_left₀ ((sq_nonneg _).trans (retain_lower l u)) (retain_cap l u) 2

/-- The cubic correction pays for the excess of physical failure over the residual (eq:stop). -/
theorem excess : m.failure-m.W ≤ (106/100:ℝ) • (m.good*m.H) := by
  have h : m.part (retention - id^2) ≤ m.part ((106/100:ℝ) • (id^2*(1-id))) :=
    m.part_le fun _ a b => retain_gap a b
  rw [part_sub,part_good,part_scale,part_H] at h
  rw [failure,W,sub_sub_sub_cancel_left]
  exact h

/-- Retain the lower bound supplied by the polynomial branch (eq:stop). -/
theorem retained : (51/100:ℝ) • ((1/2:ℝ) • m.P + m.good) ≤ m.N := by
  rw [← m.part_good,← m.part_one,← part_scale,← part_add,← part_scale]
  exact m.part_le fun z _ _ => by
    change 51/100*((1/2:ℝ)*1+z^2) ≤ retention z
    rw [mul_one]
    exact le_max_left _ _

/-- Restore a function equal to one at the fallback eigenvalue (eq:stop). -/
lemma separate (g : ℝ → ℝ) (k : g (1/2) = 1) :
    m.T₀ + m.part g = fc m.Z_pos g := by simpa only [k,one_smul] using m.decomp g

/-- Split the complement of the label part into fallback and remaining labels (eq:stop). -/
lemma unit_split (g : ℝ → ℝ) : 1 - m.part g = m.T₀ + m.part (1-g) := by
  rw [part_sub,part_one,P]
  abel

/-- Bound physical failure by twice the dual deficit (eq:stop). -/
theorem stop : m.failure ≤ (2:ℝ) • m.H := by
  have h : m.part (1-id^2) ≤ m.part ((2:ℝ) • (1-id)) := by
    apply m.part_le
    intro x _ _
    change 1-x^2 ≤ 2*(1-x)
    nlinarith [sq_nonneg (x-1)]
  rw [failure,← m.part_good,unit_split]
  refine (add_le_add_right h _).trans_eq ?_
  rw [m.separate _ (by norm_num),map_smul,map_sub,map_one,fc_id]
  rfl

/-- Reciprocal spectral function of the dual (eq:stop). -/
def invZ := fc m.Z_pos (fun x => 1/x)

/-- The residual is at most the inverse dual minus the identity (eq:stop). -/
lemma inverse_cap : m.W ≤ m.invZ - 1 := by
  let r := fun x : ℝ => 1/x
  have h : m.part (1-retention) ≤ m.part (r-1) :=
    m.part_le fun x _ _ => residual_cap (z:=x)
  rw [W,N,unit_split]
  refine (add_le_add_right h _).trans_eq ?_
  rw [m.separate _ (by norm_num [r]),map_sub,map_one]
  rfl

end Player
end Grove
end MIPStar.GapFormal.Dim17
end

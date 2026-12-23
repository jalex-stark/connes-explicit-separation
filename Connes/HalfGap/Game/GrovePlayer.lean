import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775

/-! The optimizer at fallback 0.39 and its physical measurement. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section

/-- Point and line data, independent of the address. -/
structure Geometry (F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  scalar : Point F → Reply F → F

structure Instruments (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  line : Line F → Projectors (Reply F) ι

structure Scan (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  lines : Point F → Draw (Line F)
  P : Point F → Line F → Projectors F ι
variable {F ι κ : Type} [Fintype F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (S : Scan F ι)

def Scan.M (z : Point F) := Leakage.avg (S.lines z) (S.P z)
variable [Nonempty F]
local notation "Pts" => (Draw.uniform (Point F))

def primary := fun z => (S.M z).E

def spread (R : Point F → F → Op ι) := 1 - mix (Pts).w fun z => ∑ a, (R z a)^2

omit [Nonempty F] in
/-- Each averaged point effect is Hermitian (eq:bothC). -/
lemma mean_star (z : Point F) (a : F) : ((S.M z).E a)ᴴ = (S.M z).E a :=
  ((S.M z).posSemidef a).isHermitian.eq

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
variable [DecidableEq F] (e : Geometry F) (M : Instruments F ι) (N : Instruments F κ)

def scan : Scan F ι where
  lines := e.lines
  P z w := HS.coarse (M.line w) (e.scalar z)

def Geometry.rawP (v : ι × κ → ℂ) :=
  (Pts).E fun z => N₂ v - ∑ a,
    pair v (((scan e M).M z).E a) (((scan e N).M z).E a)
open ScalePrice.Decoder

lemma turnP (v : ι × κ → ℂ) : e.rawP N M (reverse v) = e.rawP M N v := by
  have t := flip_pair v 1 1
  rw [pair_one,pair_one] at t
  simp only [Geometry.rawP,t,flip_pair]
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] (S : Scan F ι) (f : A → Point F → F)
local notation "Pts" => (Draw.uniform (Point F))

/-- Point effect matching the prediction of a candidate label (sec:briar). -/
def matchAt (a : A) (z : Point F) := (S.M z).E (f a z)

/-- Average prediction effect of a label (sec:briar). -/
def prediction (a : A) := mix (Pts).w (matchAt S f a)

/-- Failure effect of the label prediction (sec:briar). -/
def missLabel (a : A) := 1 - prediction S f a

/-- The auxiliary outcome earns 0.39 of the identity (sec:briar). -/
def reward : Option A → Op ι
  | none => (1/2:ℝ) • 1
  | some a => prediction S f a

omit [Fintype A] in
/-- Every prediction effect is positive (sec:briar). -/
lemma prediction_pos (a : A) : 0 ≤ prediction S f a :=
  mix_nn (Pts).pos _ fun z => mean_pos S z (f a z)

omit [Fintype A] in
/-- Every prediction effect is bounded by the identity (sec:briar). -/
lemma prediction_cap (a : A) : prediction S f a ≤ 1 :=
  (m_mono (Pts) (R:=matchAt S f a) (S:=fun _ => (1:Op ι))
    fun z => mean_le S z (f a z)).trans_eq (m_const _ _)

/-- Optimal measurement and dual for prediction with a fallback (sec:briar). -/
structure Player extends Optimize.Solution (reward S f)

/-- The optimization with fallback has a solution (sec:briar). -/
theorem exists_player : Nonempty (Player S f) := by
  have h : ∀ a, 0 ≤ reward S f a := by
    rintro (_ | a)
    · exact smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one
    · exact prediction_pos S f a
  exact (Optimize.solve _ h).map fun x => ⟨x⟩

namespace Player
variable {S f} (m : Player S f)

/-- Effect assigned to the fallback outcome (sec:briar). -/
def T₀ := m.T.E none

/-- Effect assigned to a particular label (sec:briar). -/
def T₁ (a : A) := m.T.E (some a)

/-- Total effect of all ordinary labels (sec:briar). -/
def P := 1 - m.T₀

/-- Complement of the dual operator (sec:briar). -/
def H := 1 - m.Z

/-- Success contribution of a label weighted by the dual (sec:briar). -/
def success (a : A) := m.Z*m.T₁ a*m.Z

/-- Sum of the label success contributions (sec:briar). -/
def good := ∑ a, m.success a

/-- Complement of the total success (sec:briar). -/
def failure := 1 - m.good

/-- The fallback forces the dual above 0.39 times the identity (sec:briar). -/
lemma fallback : (1/2:ℝ) • (1:Op ι) ≤ m.Z := m.lower none

/-- The dual is positive (sec:briar). -/
lemma Z_pos : 0 ≤ m.Z := (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) zero_le_one).trans m.fallback

/-- The dual is Hermitian (sec:briar). -/
lemma Z_herm : m.Zᴴ = m.Z := m.Z_pos.posSemidef.isHermitian.eq

/-- The fallback effect is positive (sec:briar). -/
lemma t0_pos : 0 ≤ m.T₀ := (m.T.posSemidef _).nonneg

/-- The effect for each label is positive (sec:briar). -/
lemma t1_pos (a : A) : 0 ≤ m.T₁ a := (m.T.posSemidef _).nonneg

/-- The sum over labels is the complement of the fallback effect (sec:briar). -/
lemma sumT : ∑ a, m.T₁ a = m.P := by
  have h := m.T.sum_eq_one
  rw [Fintype.sum_option,add_comm,← eq_sub_iff_add_eq] at h
  exact h

/-- The total label effect is positive (sec:briar). -/
lemma P_pos : 0 ≤ m.P := m.sumT ▸ sum_nonneg fun a _ => m.t1_pos a

/-- The total label effect is at most the identity (sec:briar). -/
lemma P_le : m.P ≤ 1 := sub_le_self _ m.t0_pos

/-- On the fallback effect the dual acts as 0.39 the identity (sec:briar). -/
lemma fallback_action : m.T₀*m.Z = (1/2:ℝ) • m.T₀ := by
  have h := m.toSolution.full none
  rw [reward,Matrix.mul_smul,Matrix.mul_one] at h
  exact h

/-- On a label square root the dual acts as the prediction (sec:briar). -/
lemma label_action (a : A) :
    root (m.t1_pos a)*m.Z = root (m.t1_pos a)*prediction S f a := m.slack (some a)

/-- Write each success contribution using the prediction on both sides (sec:briar). -/
lemma success_action (a : A) :
    m.success a = prediction S f a*m.T₁ a*prediction S f a := by
  have h : m.T₁ a*m.Z = m.T₁ a*prediction S f a := m.toSolution.full (some a)
  have k := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_mul,m.Z_herm,(m.t1_pos a).posSemidef.isHermitian.eq,
    (prediction_pos S f a).posSemidef.isHermitian.eq] at k
  rw [success,k,Matrix.mul_assoc,h,Matrix.mul_assoc]
end Player
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))

namespace Player
variable (m : Player S f)

/-- Each success contribution is positive (sec:briar). -/
lemma success_pos (a : A) : 0 ≤ m.success a := self_nn (m.t1_pos a) m.Z_herm

/-- Total success is positive (sec:briar). -/
lemma good_pos : 0 ≤ m.good := sum_nonneg fun a _ => m.success_pos a

/-- The successful effects leave room for the full primary variance (sec:briar). -/
theorem good_cap : m.good ≤ 1 - spread (primary S) := by
  rw [spread,sub_sub_cancel]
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

/-- The primary variance is positive (sec:briar). -/
lemma primary_pos (S : Scan F ι) : 0 ≤ spread (primary S) :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ (mean_sq S))

/-- Success is bounded by the identity (sec:briar). -/
lemma good_le : m.good ≤ 1 := m.good_cap.trans (sub_le_self _ (primary_pos S))

/-- Physical failure is positive (sec:briar). -/
lemma failure_pos : 0 ≤ m.failure := sub_nonneg.mpr m.good_le

/-- The promised state-independent decoder with a single failure symbol (sec:briar). -/
def measurement : POVM (Option A) ι where
  E a := a.elim m.failure m.success
  posSemidef a := by
    cases a
    · exact m.failure_pos.posSemidef
    · exact (m.success_pos _).posSemidef
  sum_eq_one := by
    rw [Fintype.sum_option]
    exact sub_add_cancel _ m.good

/-- Write success as the sandwich of the total label effect by the dual (sec:briar). -/
lemma good_eq : m.good = m.Z * m.P * m.Z := by
  rw [← m.sumT,Matrix.mul_sum,Matrix.sum_mul]
  rfl

/-- The dual also acts by 0.39 to the left of the fallback (sec:briar). -/
lemma left_action : m.Z*m.T₀ = (1/2:ℝ) • m.T₀ := by
  have h := congrArg Matrix.conjTranspose m.fallback_action
  simpa only [conjTranspose_mul,conjTranspose_smul,star_trivial,m.Z_herm,
    m.t0_pos.posSemidef.isHermitian.eq] using h

/-- Split the dual square into success and 0.1521 times the mass of the fallback (sec:briar). -/
theorem square : m.Z^2 = m.good + (1/4:ℝ) • m.T₀ := by
  rw [good_eq,P,Matrix.mul_sub,Matrix.mul_one,left_action,Matrix.sub_mul,
    Matrix.smul_mul,fallback_action,pow_two]
  module

end Player
end
end MIPStar.GapFormal.HalfGap.Grove
end

/-! Dual contraction, Gram factors and oriented label costs. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}

namespace Player
variable (m : Player S f)
open BridgeLift

/-- Difference of the dual and the fallback price (sec:briar). -/
def diff := m.Z - (1/2:ℝ) • (1:Op ι)

/-- The fallback effect annihilates this difference (sec:briar). -/
lemma kill : m.T₀ * m.diff = 0 := by
  rw [diff,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,m.fallback_action,sub_self]

/-- Bound the dual square after multiplying on both sides by the difference (sec:briar). -/
lemma cap_diff : m.diff*m.Z^2*m.diff ≤ m.diff*1*m.diff := by
  have h : m.diffᴴ = m.diff := (sub_nonneg.mpr m.fallback).posSemidef.isHermitian.eq
  rw [m.square,Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul,m.kill,smul_zero,
    add_zero,← Matrix.mul_assoc]
  exact sandwich_le m.good_le h

/-- Every dual eigenvalue is at most one (sec:briar). -/
lemma eigen_upper (i : ι) : BridgeLift.eig m.Z_pos i ≤ 1 := by
  let z := BridgeLift.eig m.Z_pos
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

/-- The dual is bounded by the identity (sec:briar). -/
theorem Z_le : m.Z ≤ 1 := by
  simpa only [act_eig,map_one] using act_mono m.Z_pos
    (show BridgeLift.eig m.Z_pos ≤ 1 from m.eigen_upper)

/-- The complement of the dual is positive (sec:briar). -/
lemma H_pos : 0 ≤ m.H := sub_nonneg.mpr m.Z_le

/-- The complement is bounded by every label failure (sec:briar). -/
lemma H_le (a : A) : m.H ≤ missLabel S f a := sub_le_sub_left (m.lower (some a)) _
end Player
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}

namespace Player
variable (m : Player S f)

/-- Square root factor of a label effect (eq:largeractive). -/
def U (a : A) := root (m.t1_pos a)

/-- Factor of a successful effect after applying the dual (eq:largeractive). -/
def E (a : A) := m.U a * m.Z

/-- The unweighted factor has Gram matrix equal to the label effect (eq:largeractive). -/
lemma gram_U (a : A) : Bridge.gram (m.U a) = m.T₁ a := by
  rw [Bridge.gram,U,root_star,root_sq]

/-- The weighted factor has Gram matrix equal to label success (eq:largeractive). -/
lemma gram_E (a : A) : Bridge.gram (m.E a) = m.success a := by
  rw [Bridge.gram,E,conjTranspose_mul,Z_herm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((m.U a)ᴴ)]
  have h := m.gram_U a
  unfold Bridge.gram at h
  rw [h,success]

/-- Slackness identifies multiplication by the prediction with the weighted factor
(eq:largeractive). -/
lemma U_mean (a : A) : m.U a * prediction S f a = m.E a := (m.label_action a).symm

/-- Squared dual deficit is bounded by physical failure (eq:largeractive). -/
lemma H_failure : m.H^2 ≤ m.failure := by
  have e := sq_contr m.Z_pos m.Z_le
  have a := (show m.good ≤ m.Z^2 from (le_add_of_nonneg_right
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m.t0_pos)).trans_eq m.square.symm).trans e
  rw [failure,H,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  rw [pow_two] at e
  exact sub_le_sub (sub_le_sub le_rfl a) (sub_nonneg.mpr e) |>.trans_eq (sub_zero _)

/-- Physical failure controls the sum of squared factor changes (eq:largeractive). -/
lemma gram_move :
    ∑ a, Bridge.gram (m.U a-m.E a) ≤ m.failure := by
  have e (a) : Bridge.gram (m.U a-m.E a) = m.H * m.T₁ a * m.H := by
    have k : m.U a-m.E a = m.U a * m.H := by rw [H,Matrix.mul_sub,Matrix.mul_one]; rfl
    rw [k,Bridge.gram,conjTranspose_mul,m.H_pos.posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ ((m.U a)ᴴ)]
    exact congrArg (fun X => m.H * X * m.H) (m.gram_U a)
  simp only [e,← Matrix.sum_mul,← Matrix.mul_sum,m.sumT]
  exact (sandwich_le m.P_le m.H_pos.posSemidef.isHermitian.eq).trans
    (by rw [Matrix.mul_one,← pow_two]; exact m.H_failure)
end Player
end

section
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open ScalePrice.Decoder
variable (v : ι × κ → ℂ)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)

/-- Cost of a successful label disagreeing with the opposite point readout (sec:grove). -/
def badPred (R : Scan F κ) := ∑ a, pair v (m.success a) (missLabel R f a)

/-- Mean prediction error over both orientations (sec:grove). -/
def err₂ := (badPred v m R + badPred (reverse v) n S)/2

/-- Mean physical failure over both players (sec:grove). -/
def fail₂ := (pair v m.failure 1 + pair v 1 n.failure)/2

/-- The successful label disagreement cost is nonnegative (sec:grove). -/
lemma bad_pos (R : Scan F κ) : 0 ≤ badPred v m R :=
  sum_nonneg fun a _ => pair_nn v (m.success_pos a) (sub_nonneg.mpr (prediction_cap R f a))

include n in
/-- The opposite dual deficit paired with success is paid by disagreement (sec:grove). -/
lemma cross : pair v m.good n.H ≤ badPred v m R := by
  rw [Player.good,pair_sum_l]
  exact sum_le_sum fun a _ => pair_le_r v (m.success_pos a) (n.H_le a)

end
end MIPStar.GapFormal.HalfGap.Grove
end

/-! Centered point and line estimates in dimension seventeen. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open HalfGap.Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Point at a given parameter on a line in the chosen chart (eq:cutoff). -/
def point (w : Line F) (t : F) := c.symm (run w t)

/-- Average a scalar point function along a line (eq:cutoff). -/
def along (f : Point F → ℝ) (w : Line F) := (Par).E fun t => f (point c w t)

/-- A uniform line and parameter give a uniform point (eq:cutoff). -/
lemma points (f : Point F → ℝ) :
    (Lns).E (fun w => (Par).E (fun t => f (point c w t))) = (Pts).E f := by
  simpa only [point,Draw.const] using (through_E c (fun x _ => f x)).symm

/-- Point and line averaging are adjoint for the uniform laws (eq:cutoff). -/
lemma adjoint (f : Point F → ℝ) (g : Line F → ℝ) :
    (Pts).E (fun x => f x*atPoint c g x) = (Lns).E fun w => along c f w*g w := by
  simpa only [point,atPoint,along,Draw.scale,Draw.scale'] using
    through_E c (fun x w => f x*g w)

/-- Pointwise averaging of incident lines preserves the overall mean (eq:cutoff). -/
lemma passed (g : Line F → ℝ) : (Pts).E (atPoint c g) = (Lns).E g := by
  conv_rhs => rw [← HalfGap.Curve.marginal c,Draw.bind_E]
  rfl

/-- Express line mean variance by a point and incidence covariance (eq:cutoff). -/
lemma covariance (f : Point F → ℝ) :
    (Pts).E (fun x => f x*atPoint c (along c f) x) -
    (Pts).E f*(Pts).E (atPoint c (along c f)) = Moving.variance (Lns) (along c f) := by
  rw [adjoint,passed,Moving.variance,show (Lns).E (along c f) = (Pts).E f from points c f]
  simp only [pow_two]
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Transfer the centered incidence bound to line averages (eq:cutoff). -/
theorem along_bound (f : Point F → ℝ) :
    Moving.variance (Lns) (along c f) ≤ HalfGap.W.s₀ * Moving.variance (Pts) f := by
  have s : 0 < HalfGap.W.s₀ := by norm_num [HalfGap.W.s₀]
  have e := ScalePrice.Curve.young (Pts) f (atPoint c (along c f)) s
  rw [covariance] at e
  have k := mul_le_mul_of_nonneg_left (line_bound c q (along c f)) (inv_nonneg.mpr s.le)
  rw [← mul_assoc,inv_mul_cancel₀ s.ne',one_mul] at k
  linarith only [e,k,le_abs_self (Moving.variance (Lns) (along c f))]
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open HalfGap.Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Mean vector along a line (sec:label). -/
def meanLine (f : Point F → ι → ℂ) (w : Line F) := (Par).mean fun t => f (point c w t)

omit [Fintype ι] in
/-- The mean of line means is the uniform point mean (sec:label). -/
lemma mean_line (f : Point F → ι → ℂ) : (Lns).mean (meanLine c f) = (Pts).mean f := by
  funext i
  apply Complex.ext
  · simp only [meanLine,(mean_coords ..).1]
    exact points c (fun x => (f x i).re)
  · simp only [meanLine,(mean_coords ..).2]
    exact points c (fun x => (f x i).im)

/-- Split point variance into between-line and within-line components (sec:label). -/
lemma variance_split (f : Point F → ι → ℂ) :
    Moving.var (Pts) f = Moving.var (Lns) (meanLine c f) +
      (Lns).E (fun w => Moving.var (Par) (fun t => f (point c w t))) := by
  simp only [Moving.var,mean_line,Draw.sub,points c (fun x => N₂ (f x))]
  unfold meanLine
  abel

/-- Square root of the ratio in the centered incidence bound (sec:label). -/
def ratio := √(HalfGap.W.s₀/(1-HalfGap.W.s₀))

/-- The incidence ratio is nonnegative (sec:label). -/
lemma ratio_nn : 0 ≤ ratio := sqrt_nonneg _
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the scalar incidence bound to a vector array (sec:label). -/
theorem vector_along (f : Point F → ι → ℂ) :
    Moving.var (Lns) (meanLine c f) ≤ HalfGap.W.s₀*Moving.var (Pts) f := by
  simp only [var_coords,Finset.mul_sum,mul_add,meanLine,(mean_coords ..).1,(mean_coords ..).2]
  exact sum_le_sum fun i _ => add_le_add
    (along_bound c q fun x => (f x i).re) (along_bound c q fun x => (f x i).im)

/-- Bound variation of line means by the mean within-line variance (sec:label). -/
theorem centered_along (f : Point F → ι → ℂ) :
    √(Moving.var (Lns) (meanLine c f)) ≤
    ratio * √((Lns).E (fun w => Moving.var (Par) (fun t => f (point c w t)))) := by
  have a := vector_along c q f
  rw [variance_split c f] at a
  unfold ratio
  rw [← sqrt_mul (by norm_num [HalfGap.W.s₀] : 0 ≤ HalfGap.W.s₀/(1-HalfGap.W.s₀)),div_mul_eq_mul_div]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num [HalfGap.W.s₀])]
  linarith only [a]
end

section
open Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open HalfGap.Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Moving a vector array changes its standard deviation by at most the root mean square distance
(eq:largeractive). -/
lemma move_var (p : Draw A) (u v : A → ι → ℂ) :
    √(Moving.var p u) ≤ √(p.E fun z => N₂ (u z-v z)) + √(Moving.var p v) := by
  have h := p.lift_add (fun z => Stack.triangle (u z) (v z) (p.mean v))
    (fun z => sq_nonnegative _) (fun z => sq_nonnegative _)
  have a := sqrt_le_sqrt (var_at p u (p.mean v))
  have e : p.spread v (p.mean v) = Moving.var p v := by
    rw [p.spread_eq,ip_self,Moving.var]; ring
  rw [← e]
  exact a.trans h
variable (f : Point F → ι → ℂ) (Y : Line F → F → ι → ℂ)

/-- Mean squared distance of a point array from a line and parameter array (eq:largeractive). -/
def dist := (Lns).E (fun w => (Par).E (fun t => N₂ (f (point c w t)-Y w t)))

/-- Average variance over parameters within each line (eq:largeractive). -/
def within := (Lns).E (fun w => Moving.var (Par) (Y w))

/-- The mean squared distance is nonnegative (eq:largeractive). -/
lemma dist_nn : 0 ≤ dist c f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Control the line averages of a point function using a nearby array (eq:largeractive). -/
lemma point_motion :
    √(Moving.var (Lns) (meanLine c f)) ≤ ratio*(√(dist c f Y)+√(within Y)) := by
  refine (centered_along c q f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (point c w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

end
end MIPStar.GapFormal.HalfGap.Grove
end

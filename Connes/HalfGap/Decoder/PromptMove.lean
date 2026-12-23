import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.RampScan
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.TraceRates

/-! costenergy.tex eq:varD. Transfer the sharp centered incidence
bound to the point mean of the matrix-valued readings. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
namespace Prompt
open Block
variable (T : Point F → Line F → Op ι)
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply centered incidence to the smoothed point array (eq:varD). -/
lemma smooth_bound :
    varM (Pts) (smooth c T) ≤ W.s₀ * varM (Lns) (lineMean c T) := by
  simp only [var_flat,smooth,flat_mix,var_coords,(mean_coords ..).1,(mean_coords ..).2,
    Finset.mul_sum,mul_add]
  exact sum_le_sum fun i _ => add_le_add
    (line_bound c q (fun w => (HS.flat (lineMean c T w) i).re))
    (line_bound c q (fun w => (HS.flat (lineMean c T w) i).im))

/-- Bound the variation of point means by the two conditional variances and incidence (eq:varD). -/
lemma motion :
    √(change c T) ≤ √(lineLoss c T) + √(W.s₀ * (change c T + pointLoss c T)) := by
  have r := move_var (Pts) (fun x => HS.flat (pointMean c T x))
    (fun x => HS.flat (smooth c T x))
  have d (x : Point F) : N₂ (HS.flat (pointMean c T x)-HS.flat (smooth c T x)) =
      sqF (pointMean c T x-smooth c T x) := flat_sq (pointMean c T x-smooth c T x)
  simp_rw [d,← var_flat] at r
  refine r.trans (add_le_add (sqrt_le_sqrt (discrepancy c T)) (sqrt_le_sqrt ?_))
  rw [sums]
  exact (smooth_bound c T q).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (lines_nn c T)) (by norm_num [W.s₀]))

end Prompt
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costenergy.tex eq:varD. Average change along all scales after
taking the square root of the between-point variance. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
namespace Prompt
open Block
open Ramp
variable [DecidableEq ι] (S : Scan F ι) {H : Op ι} (a : 0 ≤ H) (Q : Grid)

/-- Array of pinched cutoffs on incident point and line pairs (eq:varD). -/
def readings (u : ℝ) (x : Point F) (w : Line F) := test a (S.P x w) u
variable (l : S.lines = through c)
include l

/-- The variation of the point means is the between-point variance (eq:varD). -/
lemma change_eq (u : ℝ) : change c (readings S a u) = betweenPt S a u := by
  simp only [betweenPt,Ramp.atPoint,bary,l]
  rfl

/-- The conditional point loss is the within-point variance (eq:varD). -/
lemma points_eq (u : ℝ) : pointLoss c (readings S a u) = withinPt S a u := by
  simp only [withinPt,l]
  rfl
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Integrate the incidence comparison over the common scale rule (eq:varD). -/
lemma overall :
    √(Q.normInt (betweenPt S a)) ≤
      √(Q.normInt (fun u => lineLoss c (readings S a u))) +
      √(W.s₀ * (Q.normInt (betweenPt S a) + Q.normInt (withinPt S a))) := by
  have g := Q.lift (fun u => motion c (readings S a u) q)
    (fun _ => lines_nn _ _) (fun _ => mul_nonneg (by norm_num [W.s₀])
      (add_nonneg (change_nn _ _) (points_nn _ _)))
  simpa only [change_eq c S a l,points_eq c S a l,Grid.norm_mul,Grid.norm_add] using g
variable (paid : ∀ {H : Op ι} (a : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S a) →
  Q.normInt (fun u => lineLoss c (readings S a u)) ≤ Grove.h * energy S H)
include paid

/-- Deduce the point movement estimate from control of variation along lines (eq:varD). -/
theorem from_line : Motion S := by
  intro H a Q k
  apply absorb (Q.norm_nn (Block.between_nn S a)) (Block.D_pos S a)
  exact (overall c S a Q l q).trans
    (add_le_add (sqrt_le_sqrt (paid a Q k)) (sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (within_cap S a k))
        (by norm_num [W.s₀]))))

end Prompt
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costenergy.tex eq:varD and costscaleprice.tex. Apply the fixed
prompt calculation to the actual coarsened line projectors. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
namespace Prompt
open Block
open Ramp
variable [DecidableEq F] [DecidableEq ι] (e : Geometry F) (M : Instruments F ι)
local notation "S₁" => (scan e M)

/-- Require each pair of report readings to coincide rarely or identically on a line (eq:varD). -/
def Rare := ∀ w : Line F, HS.Collision (Par)
  (fun t => e.scalar (point c w t)) Grove.h
variable (l : e.lines = through c) (r : Rare c e)
include l r

/-- Control the integrated line variance by the collision rate times energy (eq:varD). -/
lemma line_energy {H : Op ι} (a : 0 ≤ H) (Q : Grid) (k : Fits Q (Ramp.spectra S₁ a)) :
    Q.normInt (fun u => lineLoss c (readings S₁ a u)) ≤ Grove.h * energy S₁ H := by
  rw [energy_off S₁ a.posSemidef.isHermitian.eq]
  have j : (S₁).lines = through c := l
  rw [j,through_E c (fun x w => sqF (off ((S₁).P x w) H)),← Draw.scale]
  unfold lineLoss
  rw [Grid.norm_draw]
  apply (Lns).mono
  intro w
  let f t := e.scalar (point c w t)
  exact cut_bound (M.line w) (Par) f H a Q (r w) fun i j =>
    paired_scan S₁ a k (point c w i) w (point c w j) w
variable [CharP F 2]

/-- Obtain the joint estimate for line readouts with the collision dichotomy (eq:varD). -/
theorem joint (q : Fintype.card F = 2^18) : Joint S₁ :=
  from_motion _ (from_line c S₁ l q (fun a Q k => line_energy c e M l r a Q k))

end Prompt
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. The entire joint cost holds for the verifier.
This section treats the static retained-penalty estimate and the cubic source. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel
variable [CharP F 2] (s : Fin 17 ↪ F)

omit [CharP F 2] in
/-- The actual scalar readings satisfy the required collision dichotomy (sec:scaleprice). -/
lemma rare (b : Bundle F) (q : Fintype.card F = 2^18) :
    Prompt.Rare (chart s) (b.geometry s) := by
  intro w
  have l (t : F) (x : Word F) :
      (b.geometry s).scalar (point (chart s) w t) x = evalAt (n:=13) t x := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  intro x y k
  have z := Wire.collision 13 x y k
  rw [q] at z
  have z₁ := z.trans (show ((13:ℕ):ℝ)/((2^18:ℕ):ℝ) ≤ Grove.h by norm_num [Grove.h])
  simpa only [l] using z₁

/-- The joint estimate holds for the verifier's line measurement (sec:scaleprice). -/
theorem joint (b : Bundle F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Instruments F ι) (q : Fintype.card F = 2^18) :
    Ramp.Joint (scan (b.geometry s) M) :=
  Prompt.joint _ _ M rfl (rare s b q) q

/-- The retained-penalty bound at a single arbitrary matrix contraction (sec:scaleprice). -/
def LocalStatic : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)),
      Ramp.Static (scan (b.geometry s) M) (chargeOp m)

/-- Reduce the local trace estimate to the static comparison (sec:scaleprice). -/
theorem static_trace (q : Fintype.card F = 2^18) (h : LocalStatic s) : LocalTrace s := by
  intro b ι _ _ M m
  exact Ramp.from_joint _ m (h b ι M m) (joint s b M q)

end MIPStar.GapFormal.Dim17.Codes
end

/-! costflow.tex eq:rightenergy and costblock.tex eq:common.
The auxiliary action is a sub-POVM at each point, shared across
directions. The optimal action can omit its nullspace. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

/-- Auxiliary point operators shared across all directions (eq:rightenergy). -/
abbrev Action (F ι : Type) := Point F → F → Op ι

/-- Closed constraint on the actions on the right (eq:rightenergy). -/
structure Valid (V : Action F ι) : Prop where
  pos : ∀ x a, 0 ≤ V x a
  cap : ∀ x, ∑ a, V x a ≤ 1
variable {V : Action F ι}

/-- The zero action is feasible (eq:rightenergy). -/
lemma zero_valid : Valid (0 : Action F ι) where
  pos _ _ := le_rfl
  cap _ := by simp

omit [Fintype ι] in
/-- Each feasible auxiliary effect is Hermitian (eq:rightenergy). -/
lemma Valid.herm (v : Valid V) (x : Point F) (a : F) :
    (V x a)ᴴ = V x a := (v.pos x a).posSemidef.isHermitian.eq

omit [Fintype ι] in
/-- Each auxiliary effect is at most the identity (eq:rightenergy). -/
lemma Valid.le (v : Valid V) (x : Point F) (a : F) : V x a ≤ 1 :=
  (single_le_sum (f := V x) (fun i _ => v.pos x i) (mem_univ a)).trans (v.cap x)

/-- The sum of auxiliary squares is at most the identity (eq:rightenergy). -/
lemma Valid.square (v : Valid V) (x : Point F) : ∑ a, V x a * V x a ≤ 1 := by
  refine le_trans (sum_le_sum fun a _ => ?_) (v.cap x)
  rw [← pow_two]
  exact sq_contr (v.pos x a) (v.le x a)

/-- The feasible common actions form a compact set (eq:rightenergy). -/
theorem compact_actions :
    IsCompact {V : Action F ι | Valid V} := by
  letI : CStarAlgebra (Op ι) := {}
  let C := Metric.closedBall (0 : Op ι) ‖(1:Op ι)‖
  have c : IsCompact C := isCompact_closedBall _ _
  apply (isCompact_univ_pi (fun _ : Point F =>
    isCompact_univ_pi (fun _ : F => c))).of_isClosed_subset
  · have e : {V : Action F ι | Valid V} =
        {V | ∀ x a, 0 ≤ V x a} ∩ {V | ∀ x, ∑ a, V x a ≤ 1} := by
      ext V
      exact ⟨fun g => ⟨g.pos,g.cap⟩,fun g => ⟨g.1,g.2⟩⟩
    rw [e]
    simp only [Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_le continuous_const (by fun_prop))
      (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
  · intro V h x _ a _
    rw [show C = _ from rfl,Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (h.pos x a) (h.le x a)

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex and costblock.tex, eq:common. Expectation of the sum over scalar labels. All
algebra is in the physical projectors. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Data indexed by point, private line and scalar letter (eq:common). -/
abbrev Table (F R : Type) := Point F → Line F → F → R

/-- Average an operator sum over the sampled point and line (eq:common). -/
def agg (Z : Table F (Op ι)) :=
  mix (Pts).w fun x => mix (S.lines x).w fun l => ∑ i, Z x l i

/-- Average a real sum over the sampled point and line (eq:common). -/
def sumE (f : Table F ℝ) :=
  (Pts).E fun x => (S.lines x).E fun l => ∑ i, f x l i

/-- Physical projector at a point, line and letter (eq:common). -/
def letter (x : Point F) (l : Line F) (i : F) := (S.P x l).E i
variable (Z Y : Table F (Op ι)) (f g : Table F ℝ)

/-- Operator averaging preserves sums of tables (eq:common). -/
lemma agg_add : agg S (Z+Y) = agg S Z + agg S Y := by
  simp only [agg,Pi.add_apply,sum_add_distrib,m_add]

/-- Take the adjoint inside the average of operator sums (eq:common). -/
lemma agg_star : (agg S Z)ᴴ = agg S (fun x l i => (Z x l i)ᴴ) := by
  simp only [agg,mix,conjTranspose_sum,conjTranspose_smul,star_trivial]

/-- Averaging positive entries gives a positive operator (eq:common). -/
lemma agg_pos {Z : Table F (Op ι)} (h : ∀ x l i, 0 ≤ Z x l i) : 0 ≤ agg S Z :=
  mix_nn (Pts).pos _ fun x => mix_nn (S.lines x).pos _ fun l => sum_nonneg fun i _ => h x l i

/-- Move left multiplication through the operator average (eq:common). -/
lemma agg_l (X : Op ι) :
    X * agg S Z = agg S (fun x l i => X * Z x l i) := by
  simp only [agg,← m_left,Matrix.mul_sum]

/-- Move right multiplication through the operator average (eq:common). -/
lemma agg_r (X : Op ι) :
    agg S Z * X = agg S (fun x l i => Z x l i * X) := by
  simp only [agg,← m_right,Matrix.sum_mul]

/-- Take the trace term by term in the operator average (eq:common). -/
lemma tr_agg : tr (agg S Z) = sumE S fun x l i => tr (Z x l i) := by
  simp only [agg,sumE,mixed_trace,tr_sum]

/-- The averaged sum of nonnegative numbers is nonnegative (eq:common). -/
lemma sum_pos {f : Table F ℝ} (h : ∀ x l i, 0 ≤ f x l i) : 0 ≤ sumE S f :=
  Draw.nn _ fun x => Draw.nn _ fun l => sum_nonneg fun i _ => h x l i

/-- Pointwise comparison bounds the averaged scalar sum (eq:common). -/
lemma sum_mono {f g : Table F ℝ} (h : ∀ x l i, f x l i ≤ g x l i) :
    sumE S f ≤ sumE S g :=
  Draw.mono _ fun x => Draw.mono _ fun l => sum_le_sum fun i _ => h x l i

/-- Averaging all physical letter projectors gives the identity (eq:common). -/
lemma agg_letter : agg S (letter S) = 1 := by simp only [agg,letter,Projectors.sum,m_const]

omit [Nonempty F] in
/-- Each physical letter is an orthogonal projection (eq:common). -/
lemma letter_orth (x : Point F) (l : Line F) (i : F) : Orth (letter S x l i) :=
  orth (S.P x l) i

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:variational. Optimize on a compact set of
positive matrices and common auxiliary actions. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable [Nonempty F] (S : Scan F ι)
variable (T X : Op ι) (V : Action F ι)

/-- Label discrepancies, before averaging the squared norms (eq:variational). -/
def errorAt (x : Point F) (l : Line F) (i : F) :=
  letter S x l i * X - X * V x i

/-- The common-action cost at a specified feasible choice (eq:variational). -/
def effort := sumE S (fun x l i => sqF (errorAt S X V x l i))/2

/-- Trace reward minus the common action penalty (eq:variational). -/
def payoff := tr ((1-T)*(X*Xᴴ)) - lam*effort S X V

/-- The mean squared discrepancy cost is nonnegative (eq:variational). -/
lemma effort_nn : 0 ≤ effort S X V :=
  div_nonneg (sum_pos S fun _ _ _ => sqF_nn _) (by norm_num)

/-- The zero input has zero payoff (eq:variational). -/
lemma zero_payoff : payoff S T 0 V = 0 := by
  simp [payoff,effort,sumE,errorAt,sqF,dot,tr,Draw.const]

/-- Effort is quadratic under real scaling (eq:variational). -/
lemma effort_scale (r : ℝ) : effort S (r • X) V = r^2*effort S X V := by
  simp only [effort,errorAt,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Block.sq_scale,
    sumE,← Finset.mul_sum,Draw.scale]
  ring

/-- Payoff is quadratic under real scaling (eq:variational). -/
lemma payoff_scale (r : ℝ) : payoff S T (r • X) V = r^2*payoff S T X V := by
  rw [payoff,payoff,effort_scale,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,tr_smul,tr_smul]
  ring

/-- Effort varies continuously in the input and auxiliary action (eq:variational). -/
lemma cont_effort :
    Continuous (fun z : Op ι × Action F ι => effort S z.1 z.2) := by
  unfold effort sumE Draw.E sqF dot errorAt
  apply Continuous.div_const
  apply continuous_finset_sum
  intro x _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro l _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro i _
  apply cont_trace.comp
  fun_prop

/-- Joint continuity of the payoff (eq:variational). -/
lemma cont_payoff :
    Continuous (fun z : Op ι × Action F ι => payoff S T z.1 z.2) := by
  apply Continuous.sub _ (continuous_const.mul (cont_effort S))
  apply cont_trace.comp
  fun_prop

/-- A joint maximum with the trace bounded above by one (eq:variational). -/
structure Choice (B : Op ι) (V : Action F ι) : Prop where
  pos : 0 ≤ B
  mass : tr B ≤ 1
  valid : Valid V
  best : ∀ Y : Op ι, 0 ≤ Y → tr Y ≤ 1 → ∀ W, Valid W →
    payoff S T Y W ≤ payoff S T B V

/-- Select a maximizing positive matrix and auxiliary action on the compact domain
(eq:variational). -/
theorem choose : ∃ B V, Choice S T B V := by
  have c := (compact_mass (ι := ι) 1).prod (compact_actions (F := F) (ι := ι))
  have n : {Y : Op ι | 0 ≤ Y ∧ tr Y ≤ 1}.Nonempty := ⟨0,le_rfl,by simp [tr]⟩
  obtain ⟨⟨B,W⟩,g,m⟩ := c.exists_isMaxOn
    (n.prod (show {Y : Action F ι | Valid Y}.Nonempty from ⟨0,zero_valid⟩))
    (cont_payoff S T).continuousOn
  exact ⟨B,W,g.1.1,g.1.2,g.2,fun Y p q U v => m (a := (Y,U)) ⟨⟨p,q⟩,v⟩⟩

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Homogeneous form of the positive tests in costflow.tex eq:variational. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable [Nonempty F] (S : Scan F ι)
namespace Choice
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
include k

/-- The maximizing input is Hermitian (eq:variational). -/
lemma star : Bᴴ = B := k.pos.posSemidef.isHermitian.eq

/-- The maximum payoff is nonnegative (eq:variational). -/
lemma nonneg : 0 ≤ payoff S T B V := by
  have m := k.best 0 le_rfl (by simp [tr]) _ zero_valid
  rwa [zero_payoff] at m

/-- Compare any positive test with the optimum using squared trace scaling (eq:variational). -/
theorem test {Y : Op ι} (p : 0 ≤ Y) {W : Action F ι} (w : Valid W) :
    payoff S T Y W ≤ payoff S T B V * (tr Y)^2 := by
  rcases (positive p).eq_or_lt with a|a
  · rw [zero_mass p a.symm,zero_payoff]
    exact mul_nonneg k.nonneg (sq_nonneg _)
  have m := k.best ((tr Y)⁻¹ • Y) (smul_nonneg (by positivity) p)
    (by rw [tr_smul,inv_mul_cancel₀ a.ne']) W w
  rwa [payoff_scale,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < tr Y ^ 2),mul_comm (tr Y ^ 2)] at m

/-- A positive maximum requires unit trace at the maximizing input (eq:variational). -/
lemma normalized (g : 0 < payoff S T B V) : tr B = 1 := by
  have e : 1 ≤ tr B ^ 2 := le_of_mul_le_mul_left
    (by simpa only [mul_one] using k.test k.pos k.valid) g
  exact k.mass.antisymm (by nlinarith [positive k.pos])

end Choice
end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:variational. Polar reduction for arbitrary left perturbations. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable {Y : Op ι} (p : Polar Y)

/-- Compress the entire common action by the polar factor (eq:variational). -/
def compressAll (V : Action F ι) : Action F ι := fun x i => p.compress (V x i)

/-- Polar compression preserves feasibility of the common action (eq:variational). -/
lemma compress_valid {V : Action F ι} (h : Valid V) : Valid (compressAll p V) where
  pos x i := p.compress_nn (h.pos x i)
  cap x := by
    simpa only [compressAll,Polar.compress,Matrix.mul_sum,Matrix.sum_mul]
      using p.compress_le (h.cap x)

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Arbitrary left tests at a joint maximum in costflow.tex. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
variable [Nonempty F] (S : Scan F ι)
variable {Y : Op ι} (p : Polar Y) (V : Action F ι)

/-- Polar reduction does not increase the discrepancy cost (sec:flow). -/
lemma compress_effort : effort S p.X (compressAll p V) ≤ effort S Yᴴ V := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro x l i
  refine le_trans (le_of_eq ?_) (HS.right (co_contract p) (errorAt S Yᴴ V x l i))
  rw [errorAt,errorAt,compressAll,p.press,Matrix.sub_mul,Matrix.mul_assoc _ Yᴴ,recover]

/-- Reducing to the positive polar factor does not lower the payoff (sec:flow). -/
lemma compress_payoff (T : Op ι) :
    payoff S T Yᴴ V ≤ payoff S T p.X (compressAll p V) := by
  rw [payoff,payoff,p.star,p.gram,conjTranspose_conjTranspose]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (compress_effort S p V) lam_pos.le) _
variable {S} {B T : Op ι} {W : Action F ι}

/-- This form includes the normalizing trace loss of a left perturbation (sec:flow). -/
theorem Choice.perturb (k : Choice S T B W) (Z : Op ι) :
    payoff S T (Z*B) W ≤ payoff S T B W * tr (Z*B*Zᴴ) := by
  let p := polar (Z*B)ᴴ
  have d := compress_payoff S p W T
  rw [conjTranspose_conjTranspose] at d
  exact d.trans ((k.test p.pos (compress_valid p k.valid)).trans
    (mul_le_mul_of_nonneg_left (polar_mass k.pos k.mass Z p) k.nonneg))

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.TraceRates

/-! costscaleprice.tex. Actual law of the scalar line readout. -/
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
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

/-- Average the cutoff over the private lines through a point (sec:scaleprice). -/
def atPoint (x : Point F) := bary (S.lines x) fun l => test h (S.P x l)

/-- The matrix G in the scale comparison (sec:scaleprice). -/
def total := bary (Pts) (atPoint S h)

/-- Index all pinched spectra by point, line and eigenvector (sec:scaleprice). -/
def spectra (i : Point F × Line F × ι) :=
  eig (pinch_pos (S.P i.1 i.2.1) h) i.2.2

/-- The two conditional means at the actual scan also have integrable hard tests
in eq:scalederivative. The same choices witness both claims. -/
theorem path_total_regular : ∃ Z, Path (total S h) Z ∧ Regular Z := by
  let p := fun x l => pinch_pos (S.P x l) h
  refine ⟨_,bary_path (Pts) (fun x => bary_path (S.lines x) fun l => path_J (p x l)),?_⟩
  exact regular_bary (Pts) fun x => regular_bary (S.lines x) fun l => regular_hard (p x l)

omit [Nonempty F] in
/-- Restrict a common exact rule to one pinched spectrum (sec:scaleprice). -/
lemma test_fits {Q : Grid} (k : Fits Q (spectra S h)) (x : Point F) (l : Line F) :
    Fits Q (eig (pinch_pos (S.P x l) h)) :=
  k.sub (fun i => (x,l,i))

/-- Convert the static estimate into a simultaneous quadrature comparison (sec:scaleprice). -/
theorem from_static {K : Op ι} (s : Static S K) :
    ∃ Q : Grid, Fits Q (spectra S h) ∧
      Q.avg (fun u => score (total S h u)) ≤
      Q.avg (fun u => digest S (priceOp S K) (total S h u)) := by
  obtain ⟨Z,k,hz⟩ := path_total_regular S h
  let φ := fun u => score (total S h u) - digest S (priceOp S K) (total S h u)
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    simp_rw [φ,mul_sub]
    exact (path_score k).sub (path_digest S k _)
  have e : (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 :=
    retained_cost k hz (fun u => digest S (priceOp S K) (total S h u))
      ((path_digest S k _).intervalIntegrable 0 1)
      (fun u a => s _ (k.pos u) (k.le u a.1))
  obtain ⟨Q,m,j⟩ := exact_grid (spectra S h) φ (fun i => eig_nonneg _ _) c
  refine ⟨Q,m,sub_nonpos.mp ?_⟩
  rw [← Grid.sub]
  exact j.le.trans e

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costramp.tex and costcharge.tex eq:capoperators. The square of the
average costs at most the pinching of the original square. -/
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
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

/-- Bound the square of the total cutoff by the average of individual squares (eq:capoperators). -/
lemma total_contraction (u : ℝ) :
    (total S h u)^2 ≤ mix (Pts).w (fun x => mix (S.lines x).w
      (fun l => (test h (S.P x l) u)^2)) := by
  exact (mean_contraction (Pts) (fun x => atPoint S h x u) fun x =>
    mix_nn (S.lines x).pos _ fun l => cut_nn _ u).trans
    (m_mono _ fun x => mean_contraction (S.lines x) (fun l => test h (S.P x l) u)
      (fun l => cut_nn _ u))

/-- Compare the squares under a positive trace weight (eq:capoperators). -/
lemma price_contraction {P : Op ι} (p : 0 ≤ P) (u : ℝ) :
    tr (P*(total S h u)^2) ≤ (Pts).E (fun x => (S.lines x).E
      (fun l => tr (P*(test h (S.P x l) u)^2))) := by
  simpa only [← m_left,mixed_trace] using bound_right (total_contraction S h u) p
variable {Q : Grid} (b : Fits Q (spectra S h))
include b

/-- Bound the integrated price using the pinching of the original square (eq:capoperators). -/
lemma integrated_price {P : Op ι} (p : 0 ≤ P) :
    Q.avg (fun u => tr (P*(total S h u)^2)) ≤ 74/69 * tr (P*D S (X^2)) := by
  refine (Q.mono (price_contraction S h p)).trans ?_
  simp only [Grid.draw,D,← m_left,mixed_trace,← Draw.scale]
  apply Draw.mono
  intro x
  apply Draw.mono
  intro l
  rw [test,trace_pair _ (test_fits S h b x l)]
  exact mul_le_mul_of_nonneg_left (bound_right
    (sub_nonneg.mp (defect_pos (S.P x l) X h.posSemidef.isHermitian.eq)) p) (by norm_num)

/-- Transfer the integrated price to the propagated charge by trace symmetry (eq:capoperators). -/
lemma charge {K : Op ι} (p : 0 ≤ K) :
    β^2/(2*θ)*Q.avg (fun u => tr (priceOp S K*(total S h u)^2)) ≤
       (coeff/θ)*tr (K*tau S (X^2)) := by
  have e := mul_le_mul_of_nonneg_left (integrated_price S h b (price_pos S p))
    (show 0 ≤ β^2/(2*θ) by norm_num [β,θ])
  refine e.trans_eq ?_
  rw [priceOp,Matrix.smul_mul,tr_smul,geo_trace,tau]
  unfold coeff t β θ
  ring

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. Recover mass and the exact variance loss
from the two moments in the polynomial comparison. -/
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
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)

/-- Average square trace before averaging cutoffs (sec:scaleprice). -/
def pre (u : ℝ) := (Pts).E (fun x => (S.lines x).E
  (fun l => tr ((test h (S.P x l) u)^2)))

/-- Variance lost by squaring after averaging the cutoffs (sec:scaleprice). -/
def spread (u : ℝ) := pre S h u - tr ((total S h u)^2)
variable {Q : Grid} (b : Fits Q (spectra S h))
include b

/-- Recover the first moment of the full mean cutoff (sec:scaleprice). -/
lemma first_total :
    Q.avg (fun u => tr (total S h u)) = 37/32 * tr (X * D S X) := by
  simp only [total,atPoint,bary,mixed_trace,Grid.draw,D,← m_left,
    ← Draw.scale]
  exact Draw.cong _ fun x => Draw.cong _ fun l => by
    rw [test,trace_first _ (test_fits S h b x l),mass_pinched h]

/-- Recover the second moment before taking the mean cutoff (sec:scaleprice). -/
lemma second_pre : Q.avg (pre S h) = 74/69 * tr (X * D S X) := by
  unfold pre
  simp only [Grid.draw,D,← m_left,mixed_trace,← Draw.scale]
  exact Draw.cong _ fun x => Draw.cong _ fun l => by
    rw [test,trace_second _ (test_fits S h b x l),mass_pinched h]

/-- Express the integrated score by the pinched mass and the variance loss (sec:scaleprice). -/
lemma score_total :
    Q.avg (fun u => score (total S h u)) =
      gain*(tr (X^2)-energy S X) - cv*β^2*Q.avg (spread S h) := by
  unfold spread score
  rw [Grid.add,Grid.mul,Grid.mul,Grid.sub,first_total S h b,second_pre S h b,energy,
    pow_two X]
  unfold gain cv powerRatio t β
  ring

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. Reduce the linear price inequality to the
static comparison and the joint block and incidence estimate. -/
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
namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee
variable {X : Op ι} (h : 0 ≤ X)
open Real
local notation "C₁" => (Channel.variance (primary S))

/-- Compute energy by averaging off-diagonal squared norms (sec:scaleprice). -/
lemma energy_off (a : Xᴴ = X) : energy S X =
    (Pts).E (fun x => (S.lines x).E (fun l => sqF (off (S.P x l) X))) := by
  simp only [energy,D,← m_left,mixed_trace,off_sq,← diag_dot,Draw.sub,Draw.const]
  simp only [sqF,dot,a]

/-- The energy of a positive input is nonnegative (sec:scaleprice). -/
lemma en_pos (a : 0 ≤ X) : 0 ≤ energy S X := by
  rw [energy_off S a.posSemidef.isHermitian.eq]
  exact Draw.nn _ fun _ => Draw.nn _ fun _ => sqF_nn _

/-- The variance trace against an input square is nonnegative (sec:scaleprice). -/
lemma var_pos (a : 0 ≤ X) : 0 ≤ tr (C₁ * X^2) :=
  positive_pair (Player.primary_pos _) (Channel.sq_pos a.posSemidef.isHermitian.eq)

/-- Joint cost at the actual eigenvalues (sec:scaleprice). -/
def Joint : Prop :=
  ∀ {X : Op ι} (h : 0 ≤ X) (Q : Grid), Fits Q (spectra S h) →
    ce*β^2*Q.avg (fun u => energy S (total S h u)) + cv*β^2*Q.avg (spread S h) ≤
      expense (√(2*tr (C₁ * X^2))) (√(energy S X))

/-- Combine the static and joint bounds into a linear trace estimate (sec:scaleprice). -/
theorem paid {K : Op ι} (p : 0 ≤ K) (s : Static S K) (j : Joint S) (a : 0 ≤ X) :
    Paid (tr (X^2)) (tr (C₁ * X^2)) (energy S X) (tr (K*tau S (X^2))) := by
  apply Bill.pay (var_pos S a) (en_pos S a)
  obtain ⟨Q,b,d⟩ := from_static S a s
  unfold digest at d
  rw [score_total S a b,Grid.add,Grid.mul,Grid.mul] at d
  linarith only [d,j a Q b,charge S a b p]

/-- Specialize the integrated comparison to the charge of a player (sec:scaleprice). -/
theorem from_joint {f : A → Point F → F} (m : Player S f)
    (s : Static S (chargeOp m)) (j : Joint S) : TraceBound m := by
  intro Y l
  simpa only [pow_two] using paid S (charge_pos m) s j l

end Ramp
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex and costramp.tex. The independent-prompt full
discrepancy equals twice the primary variance. -/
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
namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill
variable {Q : Grid}
variable {H : Op ι} (h : 0 ≤ H) (p : Draw A) (T : A → Projectors F ι)
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

include h in
/-- Average the independent prompt identity over points (sec:flow). -/
lemma delta_average :
    (Pts).E (fun x => avgfull (S.lines x) (S.P x) H) = 2*tr (C₁*H^2) := by
  simp only [avgfull_var h,Channel.variance,Matrix.sub_mul,tr_sub,← m_right,
    mixed_trace,Draw.scale,Draw.sub,Draw.const,primary,Scan.M]

end Block
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. Aggregate simultaneous bounds over points. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 230000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill
variable {Q : Grid}
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Twice the directional variance trace (sec:scaleprice). -/
def D₀ (H : Op ι) := 2*tr (C₁*H^2)

/-- Average discarded cost over all points (sec:scaleprice). -/
def A₀ (H : Op ι) := (Pts).E fun x => avglost (S.lines x) (S.P x) H

/-- Mean conditional variance of the cutoffs (sec:scaleprice). -/
def withinPt (u : ℝ) := (Pts).E fun x => cond h (S.lines x) (S.P x) u

/-- Variance of cutoff means between points (sec:scaleprice). -/
def betweenPt (u : ℝ) := varM (Pts) fun x => atPoint S h x u

/-- Mean pinching energy evaluated at the separate point means (sec:scaleprice). -/
def atEnergy (u : ℝ) := (Pts).E fun x => (S.lines x).E fun l =>
  sqF (off (S.P x l) (atPoint S h x u))

/-- The average discarded cost is nonnegative (sec:scaleprice). -/
lemma A_pos (H : Op ι) : 0 ≤ A₀ S H := by
  unfold A₀ avglost lost ends
  exact (Pts).nn fun x => (S.lines x).nn fun _ => (S.lines x).nn fun _ =>
    sum_nonneg fun _ _ => add_nonneg (sqF_nn _) (sqF_nn _)

include h in
/-- The directional variance trace is nonnegative (sec:scaleprice). -/
lemma D_pos : 0 ≤ D₀ S H := mul_nonneg (by norm_num) (var_pos S h)

include h in
/-- Bound the discarded cost by twice the directional budget (sec:scaleprice). -/
lemma A_cap : A₀ S H ≤ 2*D₀ S H := by
  have e := (Pts).mono fun x => lost_cap h (S.lines x) (S.P x)
  rw [Draw.scale,delta_average h S] at e
  exact e

end Block
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. Change the point mean to the global mean only
in the energy term. -/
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
namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill
variable {Q : Grid}
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
open Real

/-- The between-point variance is nonnegative (sec:scaleprice). -/
lemma between_nn (u : ℝ) : 0 ≤ betweenPt S h u := mpos _ _

/-- The energy of the point means is nonnegative (sec:scaleprice). -/
lemma at_nn (u : ℝ) : 0 ≤ atEnergy S h u := Draw.nn _ fun _ => Draw.nn _ fun _ => sqF_nn _

omit [Field F] in
/-- The mean cutoff at each point is positive (sec:scaleprice). -/
lemma at_pos (x : Point F) (u : ℝ) : 0 ≤ atPoint S h x u :=
  mix_nn (S.lines x).pos _ fun _ => cut_nn _ u

/-- The full mean cutoff is positive (sec:scaleprice). -/
lemma total_pos (u : ℝ) : 0 ≤ Ramp.total S h u :=
  mix_nn (Pts).pos _ fun x => at_pos S h x u

/-- Pass from one point mean to the full mean in its conditional energy (sec:scaleprice). -/
lemma shift_point (u : ℝ) (x : Point F) :
    √((S.lines x).E (fun l => sqF (off (S.P x l) (Ramp.total S h u)))) ≤
    √((S.lines x).E (fun l => sqF (off (S.P x l) (atPoint S h x u)))) +
      √(sqF (atPoint S h x u-Ramp.total S h u)) := by
  simpa only [Draw.const] using (S.lines x).lift_add
    (fun l => shift (S.P x l) (atPoint S h x u) (Ramp.total S h u))
    (fun _ => sqF_nn _) (fun _ => sqF_nn _)

/-- Pay for changing all point means by the between-point variance (sec:scaleprice). -/
lemma shift_total (u : ℝ) :
    √(energy S (Ramp.total S h u)) ≤ √(atEnergy S h u) + √(betweenPt S h u) := by
  rw [energy_off S (total_pos S h u).posSemidef.isHermitian.eq,betweenPt,← centered]
  exact (Pts).lift_add (shift_point S h u) (fun _ => Draw.nn _ fun _ => sqF_nn _)
    (fun _ => sqF_nn _)

/-- Integrate the change of the mean in the energy estimate (sec:scaleprice). -/
lemma move_energy (Q : Grid) :
    √(Q.normInt (fun u => energy S (Ramp.total S h u))) ≤
      √(Q.normInt (atEnergy S h)) + √(Q.normInt (betweenPt S h)) :=
  Q.lift (shift_total S h) (at_nn S h) (between_nn S h)

end Block
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. Aggregate simultaneous bounds over points. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 270000
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill
variable {Q : Grid}
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
variable (fit : Fits Q (Ramp.spectra S h))
include fit

omit [Field F] in
/-- The common rule pairs any two sampled spectra (sec:scaleprice). -/
lemma paired_scan (x : Point F) (l : Line F) (y : Point F) (w : Line F) :
    Paired (pinch_pos (S.P x l) h) (pinch_pos (S.P y w) h) Q :=
  ⟨test_fits S h fit x l,test_fits S h fit y w,fun i j => fit.joint (x,l,i) (y,w,j)⟩

/-- Bound the within-point variance by the blended directional budget (sec:scaleprice). -/
lemma within_cap : Q.normInt (withinPt S h) ≤ blend * D₀ S H := by
  have e := (Pts).mono fun x => cond_bound h (S.lines x) (S.P x)
    (fun i j => paired_scan S h fit x i x j)
  rw [Draw.scale,delta_average h S] at e
  unfold withinPt
  rw [Grid.norm_draw]
  exact e

/-- Retain the discarded cost in the within-point variance estimate (sec:scaleprice). -/
lemma within_end : 2*Q.normInt (withinPt S h) ≤ 2*D₀ S H - (1-1/t)*A₀ S H := by
  have e := (Pts).mono fun x => cond_lost h (S.lines x) (S.P x)
    (fun i j => paired_scan S h fit x i x j)
  simp only [Draw.sub,Draw.scale,delta_average h S] at e
  unfold withinPt
  rw [Grid.norm_draw]
  exact e

/-- Bound the energy at the point means by the discarded cost (sec:scaleprice). -/
lemma point_energy : Q.normInt (atEnergy S h) ≤ A₀ S H/t := by
  unfold atEnergy atPoint bary
  rw [Grid.norm_draw]
  refine ((Pts).mono fun x => off_cost h (S.lines x) (S.P x)
    (test_fits S h fit x)).trans_eq ?_
  simp only [A₀,div_eq_mul_inv,Draw.scale']

end Block
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex, joint cost with exact splitting of the
conditional and between-point variances. -/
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
namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Bill
variable {Q : Grid}
variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
open Real

/-- Split total spread into within-point and between-point variance (sec:scaleprice). -/
lemma split_spread (u : ℝ) : Ramp.spread S h u = withinPt S h u + betweenPt S h u := by
  have k (x : Point F) (l : Line F) : 0 ≤ test h (S.P x l) u := cut_nn _ _
  rw [Ramp.spread,withinPt,betweenPt,varM]
  simp only [cond,varM,Draw.sub,sq_trace (k _ _),pre]
  rw [← sq_trace (total_pos S h u)]
  unfold Ramp.total atPoint bary
  abel

/-- Spectral incidence estimate, a hypothesis of the joint bound below (sec:scaleprice). -/
def Motion : Prop :=
  ∀ {H : Op ι} (h : 0 ≤ H) (Q : Grid), Fits Q (Ramp.spectra S h) →
    √(Q.normInt (betweenPt S h)) ≤ wedge (√(D₀ S H)) (√(energy S H))

/-- Obtain the joint price from the bound on movement between points (sec:scaleprice). -/
theorem from_motion (m : Motion S) : Joint S := by
  intro H h Q k
  have b := m h Q k
  have a := (move_energy S h Q).trans (add_le_add (sqrt_le_sqrt (point_energy S h k)) b)
  have r := joint_scalar (A_pos S H) (wedge_nn (sqrt_nonneg _) (sqrt_nonneg _)) (A_cap S h)
    a (sqrt_le_iff.mp b).2 (within_end S h k)
  have j := mul_le_mul_of_nonneg_left r span_pos.le
  unfold expense
  change _ ≤ span * (Bill.combined * (√(D₀ S H))^2 + _ + _)
  rw [sq_sqrt (D_pos S h)]
  refine le_trans (le_of_eq ?_) j
  rw [← Grid.norm_add,← show Ramp.spread S h =
    (fun u => withinPt S h u + betweenPt S h u) from funext (split_spread S h)]
  rw [show span = Fee.β^2*Ramp.scale by unfold span Ramp.scale; ring]
  rw [← Q.rescale (Ramp.spread S h),← Q.rescale (fun u => energy S (Ramp.total S h u))]
  ring

end Block
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costenergy.tex eq:varD. On incident point and line pairs the
two iterated matrix averages have the same total. -/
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
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
namespace Prompt
open Block
variable (T : Point F → Line F → Op ι)

/-- Restrict a point and line array to the parameters of a fixed line (eq:varD). -/
def onLine (w : Line F) (t : F) := T (point c w t) w

/-- Average over incident lines at each point (eq:varD). -/
def pointMean (x : Point F) := mix (through c x).w (T x)

/-- Average over parameters on each line (eq:varD). -/
def lineMean (w : Line F) := mix (Par).w (onLine c T w)

/-- Mean conditional variance along the lines (eq:varD). -/
def lineLoss := (Lns).E fun w => varM (Par) (onLine c T w)

/-- Mean conditional variance at the points (eq:varD). -/
def pointLoss := (Pts).E fun x => varM (through c x) (T x)

/-- Variance of the point means (eq:varD). -/
def change := varM (Pts) (pointMean c T)

/-- The conditional variance along lines is nonnegative (eq:varD). -/
lemma lines_nn : 0 ≤ lineLoss c T := Draw.nn _ fun _ => mpos _ _

/-- The conditional variance at points is nonnegative (eq:varD). -/
lemma points_nn : 0 ≤ pointLoss c T := Draw.nn _ fun _ => mpos _ _

/-- The variance of point means is nonnegative (eq:varD). -/
lemma change_nn : 0 ≤ change c T := mpos _ _

omit [Fintype ι] in
/-- The two orders of incidence averaging give the same matrix (eq:varD). -/
lemma mean_eq :
    mix (Pts).w (pointMean c T) = mix (Lns).w (lineMean c T) := by
  ext i j; apply Complex.ext
  · simp only [pointMean,lineMean,onLine,point,m_re]
    exact through_E c (fun x w => (T x w i j).re)
  · simp only [pointMean,lineMean,onLine,point,m_im]
    exact through_E c (fun x w => (T x w i j).im)

/-- The two conditional variance decompositions give the same total (eq:varD). -/
lemma sums :
    change c T + pointLoss c T = varM (Lns) (lineMean c T) + lineLoss c T := by
  simp only [change,pointLoss,lineLoss,varM,mean_eq,Draw.sub]
  rw [through_E c (fun x w => sqF (T x w))]
  unfold pointMean lineMean onLine point
  abel

/-- Average the line means back over a point's incident lines (eq:varD). -/
def smooth (x : Point F) := mix (through c x).w (lineMean c T)

/-- Bound the discrepancy from the smoothed mean by the variance along lines (eq:varD). -/
lemma discrepancy :
    (Pts).E (fun x => sqF (pointMean c T x-smooth c T x)) ≤ lineLoss c T := by
  have e (x : Point F) := mpos (through c x) (fun w => T x w-lineMean c T w)
  have g := (Pts).mono fun x => sub_nonneg.mp (e x)
  simp only [m_sub] at g
  refine g.trans_eq ?_
  rw [through_E c (fun x w => sqF (T x w-lineMean c T w))]
  unfold lineLoss
  exact (Lns).cong fun w => Block.centered (Par) (onLine c T w)

end Prompt
end Grove
end MIPStar.GapFormal.Dim17
end

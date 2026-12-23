import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.FlowSlope
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptMove
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costrest.tex, retained correction for an individual pinching.
Average over the hidden point and the conditional direction. -/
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
variable {T : Op ι} (a : 0 ≤ T) (Y : Op ι)

/-- Average a scalar quantity over primary line measurements (sec:inspect). -/
def readings (f : Projectors F ι → ℝ) :=
  (Pts).E fun x => (S.lines x).E fun l => f (S.P x l)

/-- Average the deficit after pinching (sec:inspect). -/
def correction (T : Op ι) := readings S fun P => spectral deficit (pinch P T)

/-- Pair the pinched shortfall with a proposed change (sec:inspect). -/
def saved := readings S fun P => tr (fc (pinch_pos P a) shortfall * pinch P Y)

/-- The line average preserves scalar inequalities (sec:inspect). -/
lemma readings_mono {f g : Projectors F ι → ℝ} (e : ∀ P, f P ≤ g P) :
    readings S f ≤ readings S g :=
  Draw.mono _ fun _ => Draw.mono _ fun _ => e _

include a in
/-- The averaged deficit is no larger than the initial deficit (sec:inspect). -/
lemma correction_le : correction S T ≤ spectral deficit T := by
  have h := readings_mono S (fun P => deficit_pinch a P)
  simpa only [correction,readings,Draw.const] using h

/-- The averaged deficit is nonnegative (sec:inspect). -/
lemma correction_nn (T : Op ι) (p : 0 ≤ T) : 0 ≤ correction S T := by
  refine Draw.nn _ fun x => Draw.nn _ fun l => ?_
  dsimp only
  rw [spectral_eq (pinch_pos (S.P x l) p)]
  apply positive
  rw [← map_zero (fc (pinch_pos (S.P x l) p))]
  exact fc_le _ fun i => sq_nonneg _

/-- Bound the perturbed correction using the saved term and a squared remainder (sec:inspect). -/
lemma correction_shift (s : ℝ) (b : 0 ≤ T+s • Y) :
    correction S (T+s • Y) ≤ correction S T - 2*s*saved S a Y + s^2*sqF Y := by
  have h (P : Projectors F ι) :
      spectral deficit (pinch P (T+s • Y)) ≤ spectral deficit (pinch P T) -
        2*s*tr (fc (pinch_pos P a) shortfall * pinch P Y) + s^2*sqF Y := by
    have e := deficit_trace (pinch_pos P a) (pinch_pos P b)
    rw [pinch_shift,add_sub_cancel_left,Matrix.mul_smul,tr_smul,Block.sq_scale] at e
    rw [pinch_shift]
    linarith only [e,mul_le_mul_of_nonneg_left (pinch_sq P Y) (sq_nonneg s)]
  simpa only [readings,correction,saved,Draw.add,Draw.sub,Draw.scale,Draw.const] using
    readings_mono S h

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! A compact maximum formulation of costflow.tex and costreuse.tex.
The final term pays the costrest.tex deficit directly at each pinching. -/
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
variable (P T Y : Op ι)

/-- Bilinear energy term in the variation of the potential (sec:flow). -/
def energyPair := tr (T*(Y-D S Y))

/-- The return functional, scaled by θ (sec:flow). -/
def potential := θ*spectral clipped T - cost P T/2 -
  θ*ce*energy S T - mult/2*correction S T

/-- Add a linear trace perturbation to the potential (sec:flow). -/
def objective (η : ℝ) (X : Op ι) := potential S P X + η*tr X

/-- The averaged correction is continuous on the feasible set (sec:flow). -/
lemma cont_correction : ContinuousOn (correction S) (domain ι) := by
  unfold correction readings Draw.E
  apply continuousOn_finset_sum
  intro x _
  apply ContinuousOn.mul continuousOn_const
  apply continuousOn_finset_sum
  intro l _
  apply ContinuousOn.mul continuousOn_const
  apply spectral_cont deficit_cont (Continuous.continuousOn ?_)
    (fun X h => pinch_pos (S.P x l) h.1)
  unfold pinch
  fun_prop

/-- Pinching energy varies continuously with the operator (sec:flow). -/
lemma cont_energy : Continuous (energy S) := by
  have d : Continuous (D S) := by
    unfold D mix pinch
    fun_prop
  unfold energy
  exact (cont_trace.comp (continuous_id.mul continuous_id)).sub
    (cont_trace.comp (continuous_id.mul d))

/-- The perturbed potential is continuous on the feasible set (sec:flow). -/
lemma cont_objective (η : ℝ) : ContinuousOn (objective S P η) (domain ι) := by
  have c : ContinuousOn (spectral clipped (ι := ι)) (domain ι) :=
    spectral_cont (G := id) clipped_cont continuousOn_id (fun X e => e.1)
  exact ((((continuousOn_const.mul c).sub ((cont_cost P).continuousOn.div_const _)).sub
    (continuousOn_const.mul (cont_energy S).continuousOn)).sub
    (continuousOn_const.mul (cont_correction S))).add
    (continuousOn_const.mul cont_trace.continuousOn)

/-- The perturbed potential attains a maximum (sec:flow). -/
theorem exists_max (η : ℝ) :
    ∃ T ∈ domain ι, IsMaxOn (objective S P η) (domain ι) T :=
  domain_compact.exists_isMaxOn ⟨0,domain_zero⟩ (cont_objective S P η)

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex eq:returnflow. Quadratic remainders for the two costs. -/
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
variable (P T Y : Op ι)
variable (s : ℝ)

/-- The line pinching average acts linearly on a perturbation (eq:returnflow). -/
lemma D_shift : D S (T+s • Y) = D S T + s • D S Y := by
  simp only [D,pinch_shift,m_add,m_scale]

/-- Expand the energy of the perturbed operator (eq:returnflow). -/
lemma energy_shift : energy S (T+s • Y) =
    energy S T + 2*s*energyPair S T Y + s^2*energy S Y := by
  have h : tr (Y*D S T) = tr (T*D S Y) := by rw [← D_trace,rotate]
  simp only [energy,energyPair,D_shift,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_sub,tr_add,tr_sub,tr_smul,h,rotate Y T]
  ring

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Local nondecrease in costreuse.tex, with a quadratic remainder
that depends on the fixed insertion. -/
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
variable (P T Y : Op ι)

/-- Coefficient controlling the quadratic remainder of the potential (sec:reuse). -/
def remainderCost := θ*radius ι*sqF Y + tr (P*(Y*Y))/2 + θ*ce*energy S Y + mult/2*sqF Y

/-- First order lower bound for the change of potential (sec:reuse). -/
def rate {T : Op ι} (a : 0 ≤ T) (Y : Op ι) :=
  tr (P*(slack T*Y)) - θ*tr (fc a demand*Y) - 2*θ*ce*energyPair S T Y + mult*saved S a Y

/-- Bound the change of potential from below through second order (sec:reuse). -/
theorem potential_shift (p : 0 ≤ P) (a : T ∈ domain ι) (b : 0 ≤ Y)
    (s : ℝ) (d : T+s • Y ∈ domain ι) :
    potential S P T + s*rate S P a.1 Y - s^2*remainderCost S P Y ≤
    potential S P (T+s • Y) := by
  have h := mul_le_mul_of_nonneg_left (reward_shift T Y s a d) θ_pos.le
  have e := mul_le_mul_of_nonneg_left (correction_shift S a.1 Y s d.1)
    (by norm_num [mult] : 0 ≤ mult/2)
  unfold potential rate remainderCost
  rw [cost_shift P T Y s p a.1 b,energy_shift]
  linarith only [h,e]

/-- One-sided joint estimate needed from the whole and separate tests (sec:reuse). -/
def Sufficient (P : Op ι) : Prop :=
  ∀ {T B : Op ι} {V : Action F ι} (a : 0 ≤ T), Choice S T B V → 0 < payoff S T B V →
    θ*tr ((1-T)*(B*B)) ≤ tr (P*(slack T*(B*B))) -
      mult*energyPair S T (B*B) + mult*saved S a (B*B)

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex. A profitable insertion points strictly into the
trace-square domain and has strictly positive perturbed first variation. -/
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
namespace Choice
include k

/-- A positive payoff gives a direction into the feasible domain (sec:flow). -/
lemma inward (g : 0 < u₀) : 0 < tr ((1-T)*(B*B)) := by
  rw [payoff,k.star] at g
  exact lt_of_le_of_lt (mul_nonneg lam_pos.le (effort_nn S B V)) (sub_pos.mp g)

/-- The squared maximizing input has positive trace at positive payoff (sec:flow). -/
lemma mass_sq (g : 0 < u₀) : 0 < tr (B*B) := by
  refine (positive (square_pos k.star)).lt_of_ne ?_
  intro h
  have w := zero_mass (square_pos k.star) h.symm
  have e := k.inward g
  rw [w,Matrix.mul_zero] at e
  simp [tr] at e

/-- The sufficient local inequality makes the insertion rate nonnegative (sec:flow). -/
lemma rate_nn {P : Op ι} (j : Sufficient S P) (a : 0 ≤ T) (g : 0 < u₀) :
    0 ≤ rate S P a (B*B) := by
  have b := bound_left (fc_le a (f := demand) (g := toll) (fun _ => demand_le _))
    (square_pos k.star)
  have h := j a k g
  have c := k.cubic a g
  unfold rate energyPair ce
  unfold energyPair at h
  norm_num [θ,z,mult,lam] at h c ⊢
  linarith only [b,h,c]

end Choice
end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:stopflow. At a perturbed maximum there can be
no positive insertion, provided the two point tests pay their local price. -/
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
variable {P : Op ι} {η : ℝ}

include k in
/-- A profitable insertion strictly increases the perturbed objective (eq:stopflow). -/
theorem Choice.strict (p : 0 ≤ P) (j : Sufficient S P) (d : T ∈ domain ι)
    (g : 0 < u₀) (h : 0 < η) :
    ∃ U ∈ domain ι, objective S P η T < objective S P η U := by
  obtain ⟨s,e,m,n⟩ := small_two (mul_pos (by norm_num : (0:ℝ)<2) (k.inward g))
    (mul_pos h (k.mass_sq g)) (sqF (B*B)) (remainderCost S P (B*B))
  have c := square_pos k.star
  have f := enter d c e m
  refine ⟨_,f,?_⟩
  have w := potential_shift S P T (B*B) p d c s f
  rw [objective,objective,tr_add,tr_smul]
  linarith only [w,mul_nonneg e.le (k.rate_nn j d.1 g),mul_lt_mul_of_pos_left n e]

/-- Stopping tests at every positive matrix and feasible common action (eq:stopflow). -/
def Stopped (S : Scan F ι) (T : Op ι) : Prop :=
  ∀ {Y : Op ι}, 0 ≤ Y → ∀ {W : Action F ι}, Valid W →
    tr ((1-T)*(Y*Y)) ≤ lam*effort S Y W

/-- Every maximizer satisfies the stopping inequality (eq:stopflow). -/
theorem stop (p : 0 ≤ P) (j : Sufficient S P) (d : T ∈ domain ι) (h : 0 < η)
    (m : IsMaxOn (objective S P η) (domain ι) T) : Stopped S T := by
  obtain ⟨B,V,r⟩ := choose S T
  have e : payoff S T B V ≤ 0 := by
    by_contra! g
    obtain ⟨U,u,w⟩ := r.strict p j d g h
    exact w.not_ge (m u)
  intro Y y W w
  have f := (r.test y w).trans (mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg _))
  rwa [payoff,y.posSemidef.isHermitian.eq,sub_nonpos] at f

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex eq:common. At one point the term due to any
right action depends on the mean effect alone. -/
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
variable (T X : Op ι) (V : Action F ι)

omit [Nonempty F] in
/-- Expand one squared discrepancy using the physical projector (eq:common). -/
lemma loss_one (b : Xᴴ = X) (x : Point F) (l : Line F) (i : F) :
    sqF (errorAt S X V x l i) =
      tr (letter S x l i*(X*X)) - refund X (letter S x l i) (V x i) := by
  have q := letter_orth S x l i
  have e : sqF (letter S x l i * X) = tr (letter S x l i*(X*X)) := by
    rw [sqF,dot,conjTranspose_mul,b,q.star,← Matrix.mul_assoc,
      Matrix.mul_assoc X (letter S x l i) (letter S x l i),q.sq,Matrix.mul_assoc,
        rotate X,Matrix.mul_assoc]
  rw [errorAt,diff,e,dot,conjTranspose_mul,b,q.star,refund]
  simp only [Matrix.mul_assoc]
  ring

omit [Nonempty F] in
/-- The average reduction depends only on the mean point effect (eq:common). -/
lemma refund_mean (x : Point F) (i : F) :
    (S.lines x).E (fun l => refund X (letter S x l i) (V x i)) =
    refund X ((S.M x).E i) (V x i) := by
  simp only [refund,Draw.sub,Draw.scale,Draw.const,← mixed_trace,m_right,m_left]
  rfl

/-- Write the effort as the input mass minus the total reduction (eq:common). -/
lemma effort_eq (b : Xᴴ = X) : 2*effort S X V = tr (X*X) -
    (Pts).E (fun x => ∑ i, refund X ((S.M x).E i) (V x i)) := by
  have e : sumE S (fun x l i => tr (letter S x l i*(X*X))) = tr (X*X) := by
    rw [← tr_agg,← agg_r,agg_letter,Matrix.one_mul]
  rw [effort,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0),← e]
  simp only [sumE,loss_one S X V b,sum_sub_distrib,Draw.sub,Draw.sum,refund_mean]

omit [Nonempty F] in
/-- The primary mean measurement is a feasible common action (eq:common). -/
lemma primary_valid : Valid (primary S) :=
  ⟨mean_pos S,fun x => (S.M x).sum_eq_one.le⟩

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costweighted.tex eq:deduct and costreuse.tex with costflow.tex, eq:stopflow. The incoming
common-action energy and an explicit terminal action. -/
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
local notation "C₁" => (Channel.variance (primary S))
variable (T X : Op ι) (V : Action F ι)

/-- Trace contribution of the difference between the two averaging channels (eq:deduct). -/
def drift := tr (X * (D S X - L S X))

/-- The directional correction is nonnegative (eq:deduct). -/
lemma drift_nn (a : 0 ≤ X) : 0 ≤ drift S X :=
  positive_pair a (sub_nonneg.mpr (compare_channels S X a))

/-- Expand the mean channel trace as a sum over point effects (eq:deduct). -/
lemma L_pair :
    tr (X*L S X) = (Pts).E (fun x => ∑ i, tr (X*(S.M x).E i*X*(S.M x).E i)) := by
  simp only [L,← m_left,mixed_trace,Matrix.mul_sum,tr_sum,Matrix.mul_assoc]

/-- Compute the exact effort for the primary common action (eq:deduct). -/
lemma effort_mean (a : Xᴴ = X) :
    2*effort S X (primary S) = 2*energy S X + 2*drift S X - tr (C₁*(X*X)) := by
  have h : (Pts).E (fun x => ∑ i, refund X ((S.M x).E i) (primary S x i)) =
      2*tr (X*L S X)-tr (L S 1*(X*X)) := by
    simp only [primary,self_refund X a (mean_star _ _ _),L,← m_left,← m_right,
      mixed_trace,Matrix.mul_sum,Matrix.sum_mul,tr_sum,sum_sub_distrib]
    simp only [← Finset.mul_sum,
      Draw.scale,Draw.sub]
  rw [effort_eq _ _ _ a,h,L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub,
    energy,drift,Matrix.mul_sub,tr_sub]
  ring

/-- Every common action pays for the energy and directional correction (eq:deduct). -/
lemma incoming (b : 0 ≤ X) (v : Valid V) :
    energy S X + drift S X ≤ 2*effort S X V := by
  rw [energy,drift,Matrix.mul_sub,tr_sub,effort_eq S X V b.posSemidef.isHermitian.eq,L_pair]
  rw [sub_add_sub_cancel]
  exact sub_le_sub_left (Draw.mono _ fun x => sum_le_sum fun i _ =>
    refund_cap X b (mean_star S x i) (v.herm x i)) _

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Directional fluctuation of an effect and the terminal cost,
costreuse.tex following eq:returnscalar. -/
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
local notation "C₁" => (Channel.variance (primary S))
variable (T X : Op ι) (V : Action F ι)

/-- Deviation of a line outcome from its point mean (eq:returnscalar). -/
def fluct (x : Point F) (l : Line F) (i : F) :=
  letter S x l i - (S.M x).E i

omit [Nonempty F] in
/-- Every line deviation is Hermitian (eq:returnscalar). -/
lemma fluct_star (x : Point F) (l : Line F) (i : F) :
    (fluct S x l i)ᴴ = fluct S x l i := by
  rw [fluct,conjTranspose_sub,mean_star,(letter_orth S x l i).star]

/-- Express the difference of channels using the line deviations (eq:returnscalar). -/
lemma fluct_pair : D S X-L S X =
    agg S fun x l i => fluct S x l i*X*fluct S x l i := by
  rw [D,L,← m_sub,agg]
  apply m_cong
  intro x
  simp only [pinch,m_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ =>
    (scatter X (S.lines x) (fun l => letter S x l i)).symm

/-- Pay for the directional correction using the primary variance (eq:returnscalar). -/
lemma drift_le (b : Xᴴ = X) : drift S X ≤ tr (C₁*(X*X)) := by
  rw [drift,← fluct_mass,fluct_pair,fluct_pair,agg_l,tr_agg,tr_agg]
  exact sum_mono S fun x l i => drift_atom X b (fluct_star S x l i)

/-- Test the stopping inequality with the primary common action (eq:returnscalar). -/
theorem Stopped.test (k : Stopped S T) (b : 0 ≤ X) :
    tr ((1-T)*(X*X)) ≤ lam*energy S X + lam/2*tr (C₁*(X*X)) := by
  have h := k b (primary_valid S)
  have e := effort_mean S X b.posSemidef.isHermitian.eq
  have f := drift_le S X b.posSemidef.isHermitian.eq
  linarith only [h,congrArg (fun t : ℝ => lam*t) e,
    mul_le_mul_of_nonneg_left f lam_pos.le]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Exact rational cubic comparisons in costreuse.tex eq:returnscalar,
with the retained deduction of costrest.tex. -/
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
namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
open Penalty
variable {x y r : ℝ}

/-- Pay for the middle branch by the immediate cubic term and the discounted gain at zero
(eq:returnscalar). -/
lemma return_pos (h : 0 ≤ x) :
    Penalty.mid x ≤ spend*x^3+decay*cash 0 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left cash_zero decay_pos.le))
  norm_num [Penalty.mid,Penalty.high,Penalty.fee,mult,θ,z,baseFee,ScalePrice.Grove.Bill.keep,spend,decay,stretch]
  linarith only [h,sq_nonneg (x-173/1000),mul_nonneg h (sq_nonneg (x-173/1000))]

/-- Pay for the excess branch near one by the discounted gain at zero (eq:returnscalar). -/
lemma return_neg (h : 0 ≤ x) : negSide x ≤ decay*cash 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left cash_zero decay_pos.le)
  norm_num [negSide,lam,Penalty.high,Penalty.mid,Penalty.fee,mult,θ,z,baseFee,ScalePrice.Grove.Bill.keep,decay,stretch]
  linarith only [h,sq_nonneg (x-317/1000),mul_nonneg h (sq_nonneg (x-317/1000))]

/-- Compare the excess cubic to the upper branch at the transformed argument (sec:inspect). -/
lemma turn_low (a : 0 ≤ turnAt x) (b : turnAt x ≤ ScalePrice.Grove.Bill.keep) :
    negSide (x-1) ≤ decay * Penalty.high (1-turnAt x) := by
  norm_num [turnAt,stretch,β,ScalePrice.Grove.Bill.keep] at a b
  have l : 0 ≤ x-148/100 := by linarith only [a]
  have r : 0 ≤ 152/100-x := by linarith only [b]
  norm_num [negSide,Penalty.high,Penalty.mid,Penalty.fee,turnAt,lam,z,baseFee,mult,
    θ,decay,stretch,β,ScalePrice.Grove.Bill.keep]
  linarith only [r,mul_nonneg r l,pow_nonneg r 3]

/-- Control the excess by the discounted corrected gain throughout the transition (sec:inspect). -/
lemma turn_cash (a : 0 ≤ turnAt x) (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * cash (turnAt x) := by
  have e : turnAt x ≤ 1 := by norm_num [turnAt,stretch,β]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (cash_low e) decay_pos.le)
  rcases le_total (turnAt x) ScalePrice.Grove.Bill.keep with g|g
  · refine (turn_low a g).trans_eq ?_
    rw [deficit,shortfall,max_eq_left (sub_nonneg.mpr g),Penalty.high]
    ring
  · rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact turn_high h

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

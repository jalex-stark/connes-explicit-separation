import Connes.GapFormal.FlowDomain

/-! costrest.tex, retained correction for an individual pinching.
Average over the hidden point and the conditional direction (sec:inspect). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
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

/-- Higher insertion multiplier for the raw line reports. -/
def big : ℝ := 165/100

/-- The same perturbed maximum argument works throughout this interval.
Its lower endpoint pays for the energy and its upper endpoint controls the return. -/
abbrev Insertion := Set.Icc mult big

def ordinaryRate : Insertion := ⟨mult,le_rfl,by norm_num [mult,big]⟩
def rawRate : Insertion := ⟨big,by norm_num [mult,big],le_rfl⟩

variable (μ : Insertion)

/-- The correction multiplier is positive. -/
lemma mult_pos : 0 < mult := by norm_num [mult]
lemma rate_pos : 0 < μ.val := mult_pos.trans_le μ.property.1

/-- Energy coefficient corresponding to the insertion multiplier. -/
def energyRate := μ.val/(2*θ)+(1-z)*lam/4

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section
variable {T : Op ι} (a : 0 ≤ T) (Y : Op ι)

/-- Average a scalar quantity over primary line measurements. -/
def readings (f : Projectors F ι → ℝ) :=
  (Pts).E fun x => (S.lines x).E fun l => f (S.P x l)

/-- Average the deficit after pinching. -/
def correction (T : Op ι) := readings S fun P => spectral deficit (pinch P T)

/-- Pair the pinched shortfall with a proposed change. -/
def saved := readings S fun P => tr (fc (pinch_pos P a) shortfall * pinch P Y)

/-- The line average preserves scalar inequalities. -/
lemma readings_mono {f g : Projectors F ι → ℝ} (e : ∀ P, f P ≤ g P) :
    readings S f ≤ readings S g :=
  Draw.mono _ fun _ => Draw.mono _ fun _ => e _

include a in
/-- The averaged deficit is no larger than the initial deficit. -/
lemma correction_le : correction S T ≤ spectral deficit T := by
  have h := readings_mono S (fun P => deficit_pinch a P)
  simpa only [correction,readings,Draw.const] using h

/-- The averaged deficit is nonnegative. -/
lemma correction_nn (T : Op ι) (p : 0 ≤ T) : 0 ≤ correction S T := by
  refine Draw.nn _ fun x => Draw.nn _ fun l => ?_
  dsimp only
  rw [spectral_eq (pinch_pos (S.P x l) p)]
  apply positive
  rw [← map_zero (fc (pinch_pos (S.P x l) p))]
  exact fc_le _ fun i => sq_nonneg _

omit [Nonempty F] in
/-- A perturbation passes linearly through pinching. -/
lemma pinch_shift (P : Projectors F ι) (s : ℝ) :
    pinch P (T+s • Y) = pinch P T + s • pinch P Y := by
  simp only [pinch,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    sum_add_distrib,Finset.smul_sum]

/-- Bound the perturbed correction using the saved term and a squared remainder. -/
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

end

/-! A compact maximum formulation of costflow.tex and costreuse.tex.
The final term pays the costrest.tex deficit directly at each pinching (sec:flow). -/
section
variable (P T Y : Op ι)

/-- Difference from the scalar upper price. -/
def slack (T : Op ι) := β • (1 : Op ι)-T

/-- Trace of the squared difference weighted by the price operator. -/
def cost := tr (P*(slack T * slack T))

/-- Bilinear energy term in the variation of the potential. -/
def energyPair := tr (T*(Y-D S Y))

/-- The return functional, scaled by θ. -/
def potential := θ*spectral clipped T - cost P T/2 -
  θ*energyRate μ*energy S T - μ.val/2*correction S T

/-- Add a linear trace perturbation to the potential. -/
def objective (η : ℝ) (X : Op ι) := potential μ S P X + η*tr X

/-- The averaged correction is continuous on the feasible set. -/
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

/-- Pinching energy varies continuously with the operator. -/
lemma cont_energy : Continuous (energy S) := by
  have d : Continuous (D S) := by
    unfold D mix pinch
    fun_prop
  unfold energy
  exact (cont_trace.comp (continuous_id.mul continuous_id)).sub
    (cont_trace.comp (continuous_id.mul d))

/-- The quadratic price is continuous. -/
lemma cont_cost : Continuous (cost P) := by
  unfold cost slack
  apply cont_trace.comp
  fun_prop

/-- The perturbed potential is continuous on the feasible set. -/
lemma cont_objective (η : ℝ) : ContinuousOn (objective μ S P η) (domain ι) := by
  have c : ContinuousOn (spectral clipped (ι := ι)) (domain ι) :=
    spectral_cont (G := id) clipped_cont continuousOn_id (fun X e => e.1)
  exact ((((continuousOn_const.mul c).sub ((cont_cost P).continuousOn.div_const _)).sub
    (continuousOn_const.mul (cont_energy S).continuousOn)).sub
    (continuousOn_const.mul (cont_correction S))).add
    (continuousOn_const.mul cont_trace.continuousOn)

/-- The perturbed potential attains a maximum. -/
theorem exists_max (η : ℝ) :
    ∃ T ∈ domain ι, IsMaxOn (objective μ S P η) (domain ι) T :=
  domain_compact.exists_isMaxOn ⟨0,domain_zero⟩ (cont_objective μ S P η)

/-! costreuse.tex eq:returnflow. Quadratic remainders for the two costs. -/
section
variable (s : ℝ)

/-- The line pinching average acts linearly on a perturbation. -/
lemma D_shift : D S (T+s • Y) = D S T + s • D S Y := by
  simp only [D,pinch_shift,m_add,m_scale]

/-- Expand the energy of the perturbed operator. -/
lemma energy_shift : energy S (T+s • Y) =
    energy S T + 2*s*energyPair S T Y + s^2*energy S Y := by
  have h : tr (Y*D S T) = tr (T*D S Y) := by rw [← D_trace,rotate]
  simp only [energy,energyPair,D_shift,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_sub,tr_add,tr_sub,tr_smul,h,rotate Y T]
  ring

omit [Fintype ι] in
/-- The difference from the scalar upper price is Hermitian. -/
lemma slack_star (a : 0 ≤ T) : (slack T)ᴴ = slack T := by
  rw [slack,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,star_trivial,
    a.posSemidef.isHermitian.eq]

omit [Fintype ι] in
/-- A perturbation subtracts the same displacement from the slack. -/
lemma slack_shift : slack (T+s • Y) = slack T - s • Y := by
  rw [slack,slack,sub_add_eq_sub_sub]

/-- Expand the quadratic cost along the proposed insertion. -/
lemma cost_shift (p : 0 ≤ P) (a : 0 ≤ T) (b : 0 ≤ Y) :
    cost P (T+s • Y) =
      cost P T - 2*s*tr (P*(slack T*Y)) + s^2*tr (P*(Y*Y)) := by
  have h := tr_flip p.posSemidef.isHermitian.eq b.posSemidef.isHermitian.eq (slack_star T a)
  simp only [cost,slack_shift,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,tr_sub,tr_smul,h]
  ring

/-- The trace radius bounds each operator in the domain. -/
lemma domain_ceiling (p : T ∈ domain ι) : T ≤ radius ι • (1:Op ι) :=
  (le_mass p.1).trans (smul_le_smul_of_nonneg_right (domain_bound p) zero_le_one)

/-- Use the clipped cubic remainder along a feasible perturbation. -/
lemma reward_shift (a : T ∈ domain ι) (b : T+s • Y ∈ domain ι) :
    spectral clipped T - s*tr (fc a.1 demand*Y) - s^2*radius ι*sqF Y ≤
      spectral clipped (T+s • Y) := by
  have h := clipped_trace a.1 b.1 radius_nn (domain_ceiling T a) (domain_ceiling _ b)
  rw [add_sub_cancel_left,Matrix.mul_smul,tr_smul,Block.sq_scale] at h
  linarith only [h]

end

/-! Local nondecrease in costreuse.tex, with a quadratic remainder
that depends on the fixed insertion (sec:reuse). -/

/-- Coefficient controlling the quadratic remainder of the potential. -/
def remainderCost := θ*radius ι*sqF Y + tr (P*(Y*Y))/2 + θ*energyRate μ*energy S Y + μ.val/2*sqF Y

/-- First order lower bound for the change of potential. -/
def rate {T : Op ι} (a : 0 ≤ T) (Y : Op ι) :=
  tr (P*(slack T*Y)) - θ*tr (fc a demand*Y) - 2*θ*energyRate μ*energyPair S T Y + μ.val*saved S a Y

/-- Bound the change of potential from below through second order. -/
theorem potential_shift (p : 0 ≤ P) (a : T ∈ domain ι) (b : 0 ≤ Y)
    (s : ℝ) (d : T+s • Y ∈ domain ι) :
    potential μ S P T + s*rate μ S P a.1 Y - s^2*remainderCost μ S P Y ≤
    potential μ S P (T+s • Y) := by
  have h := mul_le_mul_of_nonneg_left (reward_shift T Y s a d) θ_pos.le
  have e := mul_le_mul_of_nonneg_left (correction_shift S a.1 Y s d.1)
    (by have := rate_pos μ; positivity : 0 ≤ μ.val/2)
  unfold potential rate remainderCost
  rw [cost_shift P T Y s p a.1 b,energy_shift]
  linarith only [h,e]

/-- One-sided joint estimate needed from the whole and separate tests. -/
def Sufficient (P : Op ι) : Prop :=
  ∀ {T B : Op ι} {V : Action F ι} (a : 0 ≤ T), Choice S T B V → 0 < payoff S T B V →
    θ*tr ((1-T)*(B*B)) ≤ tr (P*(slack T*(B*B))) -
      μ.val*energyPair S T (B*B) + μ.val*saved S a (B*B)

end

/-! costflow.tex. A profitable insertion points strictly into the
trace-square domain and has strictly positive perturbed first variation (sec:flow). -/
variable {μ S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

section

/-- Choose a positive step small enough for two simultaneous inequalities. -/
lemma small_two {x y : ℝ} (a : 0 < x) (b : 0 < y) (r s : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t*r < x ∧ t*s < y := by
  have c : 0 < 1+|r| := by positivity
  have d : 0 < 1+|s| := by positivity
  obtain ⟨t,p,q⟩ := exists_between (lt_min (div_pos a c) (div_pos b d))
  obtain ⟨g,h⟩ := lt_min_iff.mp q
  refine ⟨t,p,lt_of_le_of_lt ?_ ((lt_div_iff₀ c).mp g),
    lt_of_le_of_lt ?_ ((lt_div_iff₀ d).mp h)⟩
  · exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self r]) p.le
  · exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self s]) p.le

namespace Choice
include k

/-- A positive payoff gives a direction into the feasible domain. -/
lemma inward (g : 0 < u₀) : 0 < tr ((1-T)*(B*B)) := by
  rw [payoff,k.star] at g
  exact lt_of_le_of_lt (mul_nonneg lam_pos.le (effort_nn S B V)) (sub_pos.mp g)

/-- The squared maximizing input has positive trace at positive payoff. -/
lemma mass_sq (g : 0 < u₀) : 0 < tr (B*B) := by
  refine (positive (square_pos k.star)).lt_of_ne ?_
  intro h
  have w := zero_mass (square_pos k.star) h.symm
  have e := k.inward g
  rw [w,Matrix.mul_zero] at e
  simp [tr] at e

/-- The sufficient local inequality makes the insertion rate nonnegative. -/
lemma rate_nn {P : Op ι} (j : Sufficient μ S P) (a : 0 ≤ T) (g : 0 < u₀) :
    0 ≤ rate μ S P a (B*B) := by
  have b := bound_left (fc_le a (f := demand) (g := toll) (fun _ => demand_le _))
    (square_pos k.star)
  have h := j a k g
  have c := k.cubic a g
  unfold rate energyPair energyRate
  unfold energyPair at h
  norm_num [θ,z,lam] at h c ⊢
  linarith only [b,h,c]

end Choice

end

/-! costflow.tex eq:stopflow. At a perturbed maximum there can be
no positive insertion, provided the two point tests pay their local price. -/
variable {P : Op ι} {η : ℝ}

/-- A sufficiently small inward insertion stays in the domain. -/
lemma enter {Y : Op ι} (d : T ∈ domain ι) (b : 0 ≤ Y)
    {s : ℝ} (p : 0 < s) (h : s*sqF Y < 2*tr ((1-T)*Y)) :
    T+s • Y ∈ domain ι := by
  refine ⟨add_nonneg d.1 (smul_nonneg p.le b),?_⟩
  rw [sq_shift,tr_add,tr_smul,dot,b.posSemidef.isHermitian.eq,rotate Y T]
  rw [Matrix.sub_mul,Matrix.one_mul,tr_sub] at h
  linarith only [d.2,mul_lt_mul_of_pos_left h p]

include k in
/-- A profitable insertion strictly increases the perturbed objective. -/
theorem Choice.strict (p : 0 ≤ P) (j : Sufficient μ S P) (d : T ∈ domain ι)
    (g : 0 < u₀) (h : 0 < η) :
    ∃ U ∈ domain ι, objective μ S P η T < objective μ S P η U := by
  obtain ⟨s,e,m,n⟩ := small_two (mul_pos (by norm_num : (0:ℝ)<2) (k.inward g))
    (mul_pos h (k.mass_sq g)) (sqF (B*B)) (remainderCost μ S P (B*B))
  have c := square_pos k.star
  have f := enter d c e m
  refine ⟨_,f,?_⟩
  have w := potential_shift μ S P T (B*B) p d c s f
  rw [objective,objective,tr_add,tr_smul]
  linarith only [w,mul_nonneg e.le (k.rate_nn j d.1 g),mul_lt_mul_of_pos_left n e]

/-- Stopping tests at every positive matrix and feasible common action. -/
def Stopped (S : Scan F ι) (T : Op ι) : Prop :=
  ∀ {Y : Op ι}, 0 ≤ Y → ∀ {W : Action F ι}, Valid W →
    tr ((1-T)*(Y*Y)) ≤ lam*effort S Y W

/-- Every maximizer satisfies the stopping inequality. -/
theorem stop (p : 0 ≤ P) (j : Sufficient μ S P) (d : T ∈ domain ι) (h : 0 < η)
    (m : IsMaxOn (objective μ S P η) (domain ι) T) : Stopped S T := by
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
end MIPStar.GapFormal.ScalePrice

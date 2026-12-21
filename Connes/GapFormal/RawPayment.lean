import Connes.GapFormal.HarmonicSylvester

/-! costcairn.tex and costreuse.tex. Higher insertion weight for long raw reports (sec:cairn). -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator

section

/-- Higher insertion multiplier used with raw line reports. -/
def big : ℝ := 165/100
/-- Adjusted energy coefficient for the raw comparison. -/
def billCE := big/(2*θ)+(1-z)*lam/4
/-- Coefficient of the raw retained deficit. -/
def billFee := big/(2*θ)
/-- Upper branch of the gain with the raw deficit price. -/
def billHigh (y : ℝ) := Penalty.mid y-billFee*(y-1+keep)^2

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (P T Y : Op ι)
/-- The return functional, scaled by θ. -/
def billPotential := θ*spectral clipped T - cost P T/2 -
  θ*billCE*energy S T - big/2*correction S T

/-- Perturb the raw potential by a trace term. -/
def billObjective (η : ℝ) (X : Op ι) := billPotential S P X + η*tr X
/-- The perturbed raw objective is continuous on the feasible set. -/
lemma billCont_objective (η : ℝ) : ContinuousOn (billObjective S P η) (domain ι) := by
  have c : ContinuousOn (spectral clipped (ι := ι)) (domain ι) :=
    spectral_cont (G := id) clipped_cont continuousOn_id (fun X e => e.1)
  exact ((((continuousOn_const.mul c).sub ((cont_cost P).continuousOn.div_const _)).sub
    (continuousOn_const.mul (cont_energy S).continuousOn)).sub
    (continuousOn_const.mul (cont_correction S))).add
    (continuousOn_const.mul cont_trace.continuousOn)

/-- Choose a maximizer of the perturbed raw objective. -/
theorem billExists_max (η : ℝ) :
    ∃ T ∈ domain ι, IsMaxOn (billObjective S P η) (domain ι) T :=
  domain_compact.exists_isMaxOn ⟨0,domain_zero⟩ (billCont_objective S P η)

/-- Quadratic error coefficient for a raw insertion. -/
def billRemainderCost := θ*radius ι*sqF Y + tr (P*(Y*Y))/2 + θ*billCE*energy S Y + big/2*sqF Y

/-- First order lower estimate for the raw insertion. -/
def billRate {T : Op ι} (a : 0 ≤ T) (Y : Op ι) :=
  tr (P*(Flow.slack T*Y)) - θ*tr (fc a demand*Y) - 2*θ*billCE*energyPair S T Y + big*saved S a Y

/-- Control the perturbed raw potential by the linear rate and quadratic remainder. -/
theorem billPotential_shift (p : 0 ≤ P) (a : T ∈ domain ι) (b : 0 ≤ Y)
    (s : ℝ) (d : T+s • Y ∈ domain ι) :
    billPotential S P T + s*billRate S P a.1 Y - s^2*billRemainderCost S P Y ≤
    billPotential S P (T+s • Y) := by
  have h := mul_le_mul_of_nonneg_left (reward_shift T Y s a d) θ_pos.le
  have e := mul_le_mul_of_nonneg_left (correction_shift S a.1 Y s d.1)
    (by norm_num [big] : 0 ≤ big/2)
  unfold billPotential billRate billRemainderCost
  rw [cost_shift P T Y s p a.1 b,energy_shift]
  linarith only [h,e]

/-- One-sided joint estimate needed from the whole and separate tests. -/
def billSufficient (P : Op ι) : Prop :=
  ∀ {T B : Op ι} {V : Action F ι} (a : 0 ≤ T), Choice S T B V → 0 < payoff S T B V →
    θ*tr ((1-T)*(B*B)) ≤ tr (P*(Flow.slack T*(B*B))) -
      big*energyPair S T (B*B) + big*saved S a (B*B)

end

/-! costflow.tex eq:stopflow for the first-game payment. -/
section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

variable {P : Op ι} {η : ℝ}

include k in
/-- The raw local inequality gives nonnegative insertion rate. -/
lemma billRate_nn {P : Op ι} (j : billSufficient S P) (a : 0 ≤ T) (g : 0 < u₀) :
    0 ≤ billRate S P a (B*B) := by
  have b := bound_left (fc_le a (f := demand) (g := toll) (fun _ => demand_le _))
    (square_pos k.star)
  have h := j a k g
  have c := k.cubic a g
  unfold billRate energyPair billCE
  unfold energyPair at h
  norm_num [θ,z,big,lam] at h c ⊢
  linarith only [b,h,c]

include k in
/-- A positive insertion strictly improves the raw perturbed objective. -/
theorem billStrict (p : 0 ≤ P) (j : billSufficient S P) (d : T ∈ domain ι)
    (g : 0 < u₀) (h : 0 < η) :
    ∃ U ∈ domain ι, billObjective S P η T < billObjective S P η U := by
  obtain ⟨s,e,m,n⟩ := small_two (mul_pos (by norm_num : (0:ℝ)<2) (k.inward g))
    (mul_pos h (k.mass_sq g)) (sqF (B*B)) (billRemainderCost S P (B*B))
  have c := square_pos k.star
  have f := enter d c e m
  refine ⟨_,f,?_⟩
  have w := billPotential_shift S P T (B*B) p d c s f
  rw [billObjective,billObjective,tr_add,tr_smul]
  linarith only [w,mul_nonneg e.le (billRate_nn k j d.1 g),mul_lt_mul_of_pos_left n e]
/-- A maximizer of the raw objective must satisfy the stopping condition. -/
theorem billStop (p : 0 ≤ P) (j : billSufficient S P) (d : T ∈ domain ι) (h : 0 < η)
    (m : IsMaxOn (billObjective S P η) (domain ι) T) : Stopped S T := by
  obtain ⟨B,V,r⟩ := choose S T
  have e : payoff S T B V ≤ 0 := by
    by_contra! g
    obtain ⟨U,u,w⟩ := billStrict r p j d g h
    exact w.not_ge (m u)
  intro Y y W w
  have f := (r.test y w).trans (mul_nonpos_of_nonpos_of_nonneg e (sq_nonneg _))
  rwa [payoff,y.posSemidef.isHermitian.eq,sub_nonpos] at f

end

/-! costreuse.tex. Cash reserve at insertion weight 1.65 (sec:reuse). -/
section
variable {x y r : ℝ}

/-- Clipped gain after the higher raw deficit price. -/
def billCash (s : ℝ) := clipped s-billFee*deficit s
/-- The raw deficit price is positive. -/
lemma billFee_pos : 0 < billFee := by norm_num [billFee,big,θ]
/-- Bound the adjusted gain below by the corrected middle branch. -/
lemma billCash_low (h : x ≤ 1) : Penalty.mid (1-x)-billFee*deficit x ≤ billCash x := by
  rw [billCash,clipped,cubic_of_le h]
  gcongr
  exact le_max_left _ _

/-- The adjusted raw gain is nonnegative. -/
lemma billCash_pos (h : 0 ≤ x) : 0 ≤ billCash x := by
  rcases le_total keep x with g|g
  · simp only [billCash,deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact le_max_right _ _
  have a : 1-keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-keep := by norm_num [keep]
  have e : 0 ≤ keep-x := by linarith
  have m : Penalty.mid (1-keep) ≤ Penalty.mid (1-x) := by
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  apply le_trans _ (billCash_low (show x ≤ 1 by linarith))
  rw [sub_nonneg,deficit,shortfall,max_eq_left e]
  refine le_trans ?_ ((show billFee*keep^2 ≤ Penalty.mid (1-keep) by
    norm_num [billFee,big,θ,keep,Penalty.mid,Penalty.baseFee,z]).trans m)
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) billFee_pos.le

/-- Evaluate a lower bound for the raw gain at zero. -/
lemma billCash_zero : billHigh 1 ≤ billCash 0 := by
  have e := billCash_low (x := 0) (by norm_num)
  simpa [deficit,shortfall,billHigh,max_eq_left (by norm_num [keep] : 0 ≤ keep)] using e

/-- Pay for the middle branch with the raw return allowance. -/
lemma billReturn_pos (h : 0 ≤ x) :
    Penalty.mid x ≤ spend*x^3+decay*billCash 0 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le))
  norm_num [Penalty.mid,billHigh,billFee,big,θ,z,Penalty.baseFee,keep,spend,decay,stretch]
  linarith only [h,sq_nonneg (x-173/1000),mul_nonneg h (sq_nonneg (x-173/1000))]

/-- Cover the excess branch near one with the raw return allowance. -/
lemma billReturn_neg (h : 0 ≤ x) : negSide x ≤ decay*billCash 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le)
  norm_num [negSide,lam,billHigh,Penalty.mid,billFee,big,θ,z,Penalty.baseFee,keep,decay,stretch]
  linarith only [h,sq_nonneg (x-317/1000),mul_nonneg h (sq_nonneg (x-317/1000))]
/-- Compare the transition interval with the upper raw branch. -/
lemma billTurn_low (a : 0 ≤ turnAt x) (b : turnAt x ≤ keep) :
    negSide (x-1) ≤ decay * billHigh (1-turnAt x) := by
  norm_num [turnAt,stretch,β,keep] at a b
  have l : 0 ≤ x-148/100 := by linarith only [a]
  have r : 0 ≤ 152/100-x := by linarith only [b]
  norm_num [negSide,billHigh,Penalty.mid,billFee,turnAt,lam,z,Penalty.baseFee,big,
    θ,decay,stretch,β,keep]
  linarith only [r,mul_nonneg r l,pow_nonneg r 3]
/-- Use the adjusted gain at the second penalty throughout the transition. -/
lemma billTurn_cash (a : 0 ≤ turnAt x) (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * billCash (turnAt x) := by
  have e : turnAt x ≤ 1 := by norm_num [turnAt,stretch,β]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (billCash_low e) decay_pos.le)
  rcases le_total (turnAt x) keep with g|g
  · refine (billTurn_low a g).trans_eq ?_
    rw [deficit,shortfall,max_eq_left (sub_nonneg.mpr g),billHigh]
    ring
  · rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact turn_high h

/-- Verify the adjusted return inequality on the left. -/
lemma billReturn_left (a : x ≤ 1) :
    Flow.cubic x ≤ spend*Flow.first x^3+decay*billCash (Flow.second x) := by
  have e := sub_nonneg.mpr a
  rw [second_zero a,cubic_of_le a,Flow.first,max_eq_left e]
  exact billReturn_pos e

/-- Verify the adjusted return inequality on the right. -/
lemma billReturn_right (a : 1 ≤ x) : Flow.cubic x ≤ decay * billCash (Flow.second x) := by
  rcases le_total (165/100) x with h|h
  · exact (return_far h).trans (mul_nonneg decay_pos.le (billCash_pos (Flow.second_pos x)))
  have e : 0 ≤ β-x := by norm_num [β]; linarith only [h]
  rw [cubic_of_ge a,Flow.second,max_eq_left e]
  change negSide (x-1) ≤ decay*billCash (max (turnAt x) 0)
  rcases le_total (turnAt x) 0 with c|c
  · rw [max_eq_right c]
    exact billReturn_neg (sub_nonneg.mpr a)
  · rw [max_eq_left c]
    exact billTurn_cash c h

/-- Obtain the raw return comparison for the clipped cubic. -/
theorem billReturn_scalar (x : ℝ) :
    clipped x ≤ spend*Flow.first x^3+decay*billCash (Flow.second x) := by
  have p := mul_nonneg spend_pos.le (pow_nonneg (Flow.first_pos x) 3)
  refine max_le ?_ (add_nonneg p (mul_nonneg decay_pos.le (billCash_pos (Flow.second_pos x))))
  rcases le_total x 1 with h|h
  · exact billReturn_left h
  · exact (billReturn_right h).trans (le_add_of_nonneg_left p)

end

/-! Use the higher energy price in the Flow.second penalty (sec:reuse). -/
section

section
open BridgeLift Block
variable {X : Op ι} (a : 0 ≤ X)
include a in
/-- Express the corrected raw trace gain using the squared shortfall. -/
lemma billCash_eq : spectral billCash X =
    spectral clipped X - billFee*spectral deficit X := by
  have e : billCash = clipped - billFee • deficit := rfl
  rw [spectral_eq a,spectral_eq a,spectral_eq a,e,map_sub,map_smul,tr_sub,tr_smul]

/-- Lift the scalar return comparison to the adjusted spectral trace. -/
lemma billReward_return :
    spectral clipped X ≤ spend*tr ((1-X)*(fc a Flow.first*fc a Flow.first)) +
      decay*spectral billCash (fc a Flow.second) := by
  have e : fc a clipped ≤ fc a (spend • (Flow.first*Flow.first*Flow.first)
    + decay • (billCash ∘ Flow.second)) := by
    apply fc_le
    intro i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
      pow_succ,pow_zero,one_mul] using billReturn_scalar (eig a i)
  rw [spectral_eq a,spectral_eq (fc_second a),fc_comp,← Matrix.mul_assoc,first_support]
  apply le_trans (mono e)
  rw [map_add,map_smul,map_smul,map_mul,map_mul,tr_add,tr_smul,tr_smul]

end

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "First" => (fc a Flow.first)
local notation "Second" => (fc a Flow.second)
/-- Pay for a stopped penalty using the raw energy price. -/
lemma billStop_price (h : Covers S P) (k : Stopped S T) (b : 0 ≤ Y) :
    θ*spend*tr ((1-T)*(Y*Y)) ≤ θ*billCE*energy S Y + tr (P*(Y*Y))/2 := by
  refine (Flow.stop_price S h k b).trans ?_
  have d : ce ≤ billCE := by norm_num [ce,billCE,mult,big,θ,z,lam]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d
    θ_pos.le) (energy_nn S b.posSemidef.isHermitian.eq)) le_rfl

include a in
/-- Compare corrected gain after costs to the raw potential. -/
lemma billCash_paid (P : Op ι) :
    θ*spectral billCash T - cost P T/2 - θ*billCE*energy S T ≤ billPotential S P T := by
  rw [billCash_eq a,billPotential]
  have e : θ*billFee = big/2 := by norm_num [billFee,big,θ]
  rw [mul_sub,← mul_assoc θ billFee,e]
  linarith only [mul_le_mul_of_nonneg_left (correction_le S a)
    (div_nonneg (by norm_num [big] : 0 ≤ big) (by norm_num : (0:ℝ)≤2))]

/-- Transfer the stopped potential to the discounted second penalty. -/
theorem billTransfer (h : Covers S P) (k : Stopped S T) :
    billPotential S P T ≤ decay*billPotential S P Second := by
  have e := mul_le_mul_of_nonneg_left (billReward_return a) θ_pos.le
  have c := billStop_price S h k (fc_first a)
  have g := reserve_price a (covers_pos S h)
  have m := mul_le_mul_of_nonneg_left (energy_share S a)
    (mul_nonneg θ_pos.le (by norm_num [billCE,big,θ,z,lam] : 0 ≤ billCE))
  have d := mul_nonneg (by norm_num [big] : 0 ≤ big/2) (correction_nn S T a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (billCash_paid S (fc_second a) P) decay_pos.le)
  rw [billPotential]
  linarith only [e,c,g,m,d]

/-- The adjusted raw potential is nonpositive on its domain. -/
theorem billNonpositive (h : Covers S P) (j : billSufficient S P) (d : T ∈ domain ι) :
    billPotential S P T ≤ 0 := by
  by_contra! r
  obtain ⟨η,p,u,_⟩ := small_two (mul_pos (sub_pos.mpr decay_lt) r)
    (by norm_num : (0:ℝ)<1) (radius ι) 0
  obtain ⟨X,x,m⟩ := billExists_max S P η
  have k : Stopped S X := billStop (covers_pos S h) j x p m
  have c := billTransfer S x.1 h k
  have l := in_domain (fc_second x.1) (second_box x.1)
  have f : billPotential S P T ≤ billObjective S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive d.1))).trans (m d)
  have g : billPotential S P (fc x.1 Flow.second) ≤ billObjective S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive l.1))).trans (m l)
  have w := mul_le_mul_of_nonneg_left g decay_pos.le
  have z := mul_le_mul_of_nonneg_left f (sub_pos.mpr decay_lt).le
  have q := mul_le_mul_of_nonneg_left (domain_bound x) p.le
  unfold billObjective at w z
  linarith only [u,c,w,z,q]

include a in
/-- Derive the raw trace gain bound using the adjusted energy coefficient. -/
theorem billBase_bound (h : Covers S P) (j : billSufficient S P) (d : T ≤ β • (1:Op ι)) :
    θ*spectral billCash T ≤ cost P T/2 + θ*billCE*energy S T := by
  linarith only [billCash_paid S a P,billNonpositive S h j (in_domain a d)]

end

/-! costcairn.tex. Reserve 92 percent of the integrated reward for raw lines (sec:cairn). -/
section
variable [Nonempty F] (S : Scan F ι)

/-- The higher deficit price preserves at least 99 percent of the corrected gain. -/
lemma keep_cash {x : ℝ} (h : 0 ≤ x) : 99/100*Flow.cash x ≤ billCash x := by
  rcases le_total keep x with g|g
  · have d : deficit x = 0 := by
      rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
      norm_num
    rw [Flow.cash,billCash,d]
    linarith only [show 0 ≤ clipped x from le_max_right _ _]
  have a : 1-keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-keep := by norm_num [keep]
  have e : 0 ≤ keep-x := by linarith
  have m : Penalty.mid (1-keep) ≤ clipped x := by
    refine le_trans ?_ (le_max_left _ _)
    rw [cubic_of_le (show x ≤ 1 by linarith)]
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  have d : deficit x ≤ keep^2 := by
    rw [deficit,shortfall,max_eq_left e]
    exact pow_le_pow_left₀ e (sub_le_self _ h) _
  norm_num [Penalty.mid,Penalty.baseFee,z,keep,Flow.cash,billCash,billFee,Penalty.fee,
    big,mult,θ] at m d ⊢
  linarith only [d,m]

/-- Retain 99 percent of the reward at the initial penalty. -/
lemma keep_reward {X : Op ι} (a : 0 ≤ X) (b : X ≤ 1) :
    99/100*Ramp.reward a ≤ spectral billCash (Flow.initial X) := by
  refine (mul_le_mul_of_nonneg_left (Flow.reward_initial a b)
    (by norm_num : (0:ℝ) ≤ 99/100)).trans ?_
  have p := Flow.initial_pos b
  have c : fc p ((99/100:ℝ) • Flow.cash) ≤ fc p billCash := by
    apply fc_le
    intro i
    exact keep_cash (BridgeLift.eig_nonneg p i)
  rw [spectral_eq p,spectral_eq p]
  simpa only [map_smul,tr_smul] using mono c

/-- costrest.tex, with the raw-line margin in the reward. -/
def Static (K : Op ι) : Prop :=
  ∀ (X : Op ι) (h : 0 ≤ X), X ≤ 1 →
    92/100*Ramp.reward h ≤ Ramp.digest S (Ramp.priceOp S K) X

/-- Allow for the energy price change and retain 92 percent in the static estimate. -/
theorem fixed {K : Op ι} (p : Covers S (Ramp.priceOp S K))
    (j : billSufficient S (Ramp.priceOp S K)) : Static S K := by
  intro X a b
  have e := billBase_bound S (Flow.initial_pos b) p j (initial_upper a)
  rw [cost_initial,energy_initial] at e
  have d := energy_nn S a.posSemidef.isHermitian.eq
  have c := positive_pair (covers_pos S p) (show 0 ≤ X^2 by
    rw [pow_two]
    exact square_pos a.posSemidef.isHermitian.eq)
  have h := keep_reward a b
  rw [Ramp.digest]
  norm_num [θ,billCE,β,ce,z,big,mult,lam] at e ⊢
  linarith only [e,d,c,h]

end

/-! costweighted.tex eq:deduct and costwhole.tex at weights 1.5 and .15. -/
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))
local notation "K₁" => ((3/2 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

/-- One block price covering both tests for the long reports. -/
def Funded (S : Scan F ι) : Prop :=
  ∀ (X : Op ι), 0 ≤ X →
    lam*(3/2*pieces S X + (big-3/2)*whole S X) + big*(1-keep)*energy S X ≤
    3/2*(c₀*tr ((Channel.variance (primary S))*(X*X)) + lam/2*tr (leaked S*(X*X))) +
      (big-θ)*lam/2*(energy S X+drift S X)

/-- costrest.tex. The first-game score needs the smaller threshold 2θ/3. -/
def ScoreBound : Prop :=
  ∀ (X : Op ι), 0 ≤ X → tr X = 1 →
    2*θ/3 ≤ 1-collision S X + 433/100*tr (C₁*X) + θ*κ₀*tr (resol S m.good * X)

/-- The price from the scaled charge is three halves of the original price. -/
lemma scale_price : P₂ = (3/2:ℝ) • P₁ := by
  rw [Ramp.price_eq,Ramp.price_eq,map_smul,smul_comm]

/-- Scale the collision comparison to the raw test weights. -/
lemma score_price (s : ScoreBound m) (X : Op ι) (h : 0 ≤ X) (q : tr X = 1) :
    θ ≤ 3/2*(1-collision S X) + tr (P₂*X) := by
  have e := bound_left (price_floor m) h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,tr_add,tr_smul,tr_smul] at e
  have v : 433/100 ≤ c₀/f₀ := by norm_num [c₀,f₀,β,lam]
  have r := mul_le_mul_of_nonneg_right v (positive_pair (Player.primary_pos S) h)
  rw [scale_price m,Matrix.smul_mul,tr_smul]
  linarith only [s X h q,e,r]

/-- Pay for the separate and whole tests at the raw weights. -/
lemma block_price (w : Funded S) (X : Op ι) (h : 0 ≤ X)
    (V : Action F ι) (v : Valid V) :
    lam*(3/2*pieces S X + (big-3/2)*whole S X) + big*(1-keep)*energy S X ≤
    tr (K₁*(X*X)) + (big-θ)*lam*effort S X V := by
  have f := mul_le_mul_of_nonneg_left (incoming S X V h v)
    (by norm_num [big,θ,lam] : 0 ≤ (big-θ)*lam)
  have g := mul_nonneg g_pos.le (positive_pair m.good_pos
    (square_pos h.posSemidef.isHermitian.eq))
  simp only [chargeOp,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  linarith only [w X h,f,g]

/-! costwhole.tex. Combine tests at the first-game rates. -/

/-- The scaled charge for a raw report is positive (costwhole.tex). -/
lemma charge_nn : 0 ≤ K₁ := smul_nonneg (by norm_num) (charge_pos m)

/-- Combine the scaled collision and block bounds into the raw insertion condition
(costwhole.tex). -/
theorem sufficient (s : ScoreBound m) (w : Funded S) : billSufficient S P₂ := by
  intro T B V a k g
  obtain ⟨u,v⟩ := k.tests g
  have f := mul_le_mul_of_nonneg_left v (by norm_num [big] : 0 ≤ big-3/2)
  have h := mul_le_mul_of_nonneg_left (score_price m s B k.pos (k.normalized g)) g.le
  have r := mul_le_mul_of_nonneg_left (loss_after S a B k.pos)
    (by norm_num [big] : 0 ≤ big)
  have b := block_price m w B k.pos V k.valid
  have c := k.price a g (charge_nn m)
  have e : payoff S T B V = tr ((1-T)*(B*B))-lam*effort S B V := by
    rw [payoff,k.star]
  have l := congrArg (fun t : ℝ => (big-θ)*t) e
  unfold Flow.slack
  linarith only [u,f,h,r,b,c,l]

/-- Conclude the static comparison for raw reports from the two tests (costwhole.tex). -/
theorem static_from_tests (s : ScoreBound m) (w : Funded S) : Static S K₁ := by
  apply fixed S _ (sufficient m s w)
  rw [scale_price m]
  exact (covers m).trans (by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (by norm_num : (1:ℝ) ≤ 3/2) (Ramp.price_pos S (charge_pos m)))

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

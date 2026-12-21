import Connes.GapFormal.FlowPlayer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! costflow.tex eq:split and costwhole.tex. Use the least common
cost for each positive test, with a feasible witness at every test. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 340000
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

/-- A feasible common action minimizes effort at each fixed input. -/
theorem minimizer : ∃ W, Valid W ∧ ∀ V, Valid V → effort S X W ≤ effort S X V := by
  have c : Continuous (fun W : Action F ι => effort S X W) := by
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
  obtain ⟨W,w,h⟩ := compact_actions.exists_isMinOn ⟨0,zero_valid⟩ c.continuousOn
  exact ⟨W,w,fun _ v => h v⟩

/-- Choose a minimizing common action. -/
def best := Classical.choose (minimizer S X)
/-- Least effort against a common action. -/
def least := effort S X (best S X)

/-- The chosen minimizer is feasible. -/
lemma best_valid : Valid (best S X) := (minimizer S X).choose_spec.1

/-- Least effort is bounded by every feasible effort. -/
lemma least_le (v : Valid V) : least S X ≤ effort S X V := (minimizer S X).choose_spec.2 V v

variable (P : Projectors F ι)

/-- Restrict an input to one outcome block. -/
def part (P : Projectors F ι) (X : Op ι) (i : F) := P.E i*X*P.E i

/-- Mean least effort for the whole pinching. -/
def whole := readings S fun P => least S (pinch P X)
/-- Mean sum of least efforts for the separate blocks. -/
def pieces := readings S fun P => ∑ i, least S (part P X i)
/-- Mean squared trace mass of outcomes summed over letters. -/
def collision := readings S fun P => ∑ i, tr (P.E i*X)^2

omit [Nonempty F] in
/-- Each outcome block of a positive input is positive. -/
lemma part_pos (b : 0 ≤ X) (i : F) : 0 ≤ part P X i :=
  self_nn b (orth P i).star

omit [Nonempty F] in
/-- The sum of the block squares is the square of the pinching. -/
lemma part_sum : ∑ i, part P X i * part P X i = pinch P X * pinch P X := by
  rw [← pow_two,square_pinched]
  apply sum_congr rfl
  intro i _
  simp only [part,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (P.E i) (P.E i),P.proj]

omit [Nonempty F] in
/-- Compute the trace mass of a block using one projection. -/
lemma part_mass (i : F) : tr (part P X i) = tr (P.E i*X) := by
  rw [part,cycle,P.proj]

end Flow
end Grove
end

/-! The separate and
whole tests have identical mass and penalty terms. -/
section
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

section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

/-- Mean trace reward after pinching. -/
def after (S : Scan F ι) (T X : Op ι) := readings S fun P =>
  tr ((1-T)*(pinch P X*pinch P X))

namespace Choice
include k

/-- Test the optimizer with an individual positive input. -/
lemma point (Y : Op ι) (p : 0 ≤ Y) :
    tr ((1-T)*(Y*Y)) - lam*least S Y ≤ u₀*(tr Y)^2 := by
  have e := k.test p (best_valid S Y)
  rwa [payoff,p.posSemidef.isHermitian.eq] at e

/-- Apply the homogeneous comparison separately to the outcome blocks. -/
lemma individual (P : Projectors F ι) :
    tr ((1-T)*(pinch P B * pinch P B)) - lam*(∑ i, least S (part P B i)) ≤
    u₀ * ∑ i, tr (P.E i*B)^2 := by
  have e := sum_le_sum (s := univ) fun i _ => k.point _ (part_pos B P k.pos i)
  simp only [sum_sub_distrib,← Finset.mul_sum,← tr_sum,part_sum,part_mass] at e
  exact e

/-- Apply the comparison once to the entire pinching. -/
lemma joint (P : Projectors F ι) (g : 0 < u₀) :
    tr ((1-T)*(pinch P B * pinch P B)) - lam*least S (pinch P B) ≤ u₀ := by
  simpa only [pinch_total,k.normalized g,one_pow,mul_one] using k.point _ (pinch_pos P k.pos)

/-- Obtain both averaged tests with the same pinched reward. -/
theorem tests (g : 0 < u₀) :
    after S T B - lam*pieces S B ≤ u₀*collision S B ∧
      after S T B - lam*whole S B ≤ u₀ := by
  have f := readings_mono S (fun P => k.individual P)
  have e := readings_mono S (fun P => k.joint P g)
  simpa only [after,pieces,collision,whole,readings,Draw.sub,Draw.scale,Draw.const]
    using And.intro f e

end Choice

end

/-! costrest.tex. Pointwise retained penalty and its expectation.
The loss in the trace-square is exactly the pinching energy (sec:inspect). -/
variable {T : Op ι} (a : 0 ≤ T) (X : Op ι)

omit [Nonempty F] in
/-- Compute the trace of a single pinching defect. -/
lemma local_defect (P : Projectors F ι) (b : 0 ≤ X) :
    tr (defectOp P X) = tr (X*X)-tr (X*pinch P X) := by
  rw [defectOp,tr_sub,pinch_total,Ramp.mass_pinched b,pow_two]

omit [Nonempty F] in
/-- Separate the pinched reward into its mean and defect terms. -/
lemma local_after (P : Projectors F ι) (b : 0 ≤ X) :
    tr ((1-T)*(pinch P X*pinch P X)) = tr (X*pinch P X) -
      tr (T*pinch P (X*X)) + tr (T*defectOp P X) := by
  rw [defectOp,Matrix.mul_sub,tr_sub,Matrix.sub_mul,Matrix.one_mul,tr_sub,
    ← pow_two,← pow_two,Ramp.mass_pinched b]
  ring

/-- Move the mean pinching inside a trace pairing. -/
lemma pinched_mean (T : Op ι) :
    readings S (fun P => tr (T * pinch P X)) = tr (T * D S X) := by
  simp only [readings,D,← m_left,mixed_trace]

/-- Keep the saved shortfall in the estimate for reward lost under pinching. -/
lemma loss_after (b : 0 ≤ X) :
    tr ((1-T)*(X*X)) - after S T X ≤
      (1-keep)*energy S X - energyPair S T (X*X) + saved S a (X*X) := by
  have h (P : Projectors F ι) := defect_pay a P b.posSemidef.isHermitian.eq
  simp_rw [local_defect X _ b] at h
  have k := readings_mono S h
  have d := pinched_mean S X X
  have f := pinched_mean S (X*X) T
  simp only [readings,Draw.sub,Draw.scale,Draw.const] at k d f
  rw [d] at k
  simp only [after,saved,readings,local_after X _ b,Draw.add,Draw.sub]
  simp only [energyPair,energy,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,tr_sub]
  linarith only [k,d,f]

end

/-! costwhole.tex with costweighted.tex eq:deduct. Explicit total
allowance for the two tests, keeping the incoming directional drift. -/
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))

/-- Target for the common-action block price. The whole test has weight U−1. -/
def BlockPrice (S : Scan F ι) : Prop :=
  ∀ (X : Op ι), 0 ≤ X →
    lam*(pieces S X + (mult-1)*whole S X) + mult*(1-keep)*energy S X ≤
    c₀*tr ((Channel.variance (primary S))*(X*X)) + lam/2*tr (leaked S*(X*X)) +
      (mult-θ)*lam/2*(energy S X+drift S X)

/-- costrest.tex, sorted version of costflow.tex eq:gupp. -/
def Scored : Prop :=
  ∀ (X : Op ι), 0 ≤ X → tr X = 1 →
    θ ≤ 1-collision S X + 433/100*tr (C₁*X) + θ*κ₀*tr (resol S m.good * X)

/-- Use the scored collision estimate to pay for the normalized point test. -/
lemma point_score (s : Scored m) (X : Op ι) (h : 0 ≤ X) (q : tr X = 1) :
    θ ≤ 1-collision S X + tr (P₁*X) := by
  have e := bound_left (price_floor m) h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,tr_add,tr_smul,tr_smul] at e
  have v : 433/100 ≤ c₀/f₀ := by norm_num [c₀,f₀,β,lam]
  have r := mul_le_mul_of_nonneg_right v (positive_pair (Player.primary_pos S) h)
  linarith only [s X h q,e,r]

/-- Use the block price and the incoming effort to pay for both tests. -/
lemma incoming_price (w : BlockPrice S) (X : Op ι) (h : 0 ≤ X)
    (V : Action F ι) (v : Valid V) :
    lam*(pieces S X + (mult-1)*whole S X) + mult*(1-keep)*energy S X ≤
    tr (chargeOp m*(X*X)) + (mult-θ)*lam*effort S X V := by
  have f := mul_le_mul_of_nonneg_left (incoming S X V h v)
    (by norm_num [mult,θ,lam] : 0 ≤ (mult-θ)*lam)
  have g := mul_nonneg g_pos.le (positive_pair m.good_pos
    (square_pos h.posSemidef.isHermitian.eq))
  simp only [chargeOp,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  linarith only [w X h,f,g]

/-! costflow.tex eq:rupper, using the sorted collision and whole-test
improvements and retaining the deficit at each pinching. -/

/-- Local point estimate from a sorted density score and a block price. -/
theorem sufficient (s : Scored m) (w : BlockPrice S) : Sufficient ordinaryRate S P₁ := by
  intro T B V a k g
  obtain ⟨u,v⟩ := k.tests g
  have f := mul_le_mul_of_nonneg_left v (by norm_num [mult] : 0 ≤ mult-1)
  have h := mul_le_mul_of_nonneg_left (point_score m s B k.pos (k.normalized g)) g.le
  have r := mul_le_mul_of_nonneg_left (loss_after S a B k.pos) mult_pos.le
  have b := incoming_price m w B k.pos V k.valid
  have c := k.price a g (charge_pos m)
  have e : payoff S T B V = tr ((1-T)*(B*B))-lam*effort S B V := by
    rw [payoff,k.star]
  have l := congrArg (fun t : ℝ => (mult-θ)*t) e
  simp only [slack,ordinaryRate]
  linarith only [u,f,h,r,b,c,l]

/-- Derive the decoder's static comparison from the collision and block estimates. -/
theorem static_from_tests (s : Scored m) (w : BlockPrice S) : Ramp.Static S (chargeOp m) :=
  player_static m (sufficient m s w)

end Flow
end Grove
end

/-! costflow.tex and costblock.tex eq:embedded. A change of variable
makes the exponential Gram representation continuous on a compact interval
for any finite list of eigenvalues, including zero. -/
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Real

variable {x y c : ℝ}

section
open MeasureTheory Set

/-- Harmonic overlap coefficient for a pair of eigenvalues. -/
def coeff (x y : ℝ) := 2*x*y/(x^2+y^2)

/-- Power function realizing the overlap coefficient by integration. -/
def feature (c x s : ℝ) := √(2*c) * x * max s 0 ^ (c*x^2-1/2)

/-- Exclude negative exponents at nonzero coordinates by choosing a common scale. -/
def Safe (c x : ℝ) : Prop := x = 0 ∨ 1 ≤ c*x^2

/-- The feature is nonnegative on nonnegative inputs. -/
lemma feature_nn (h : 0 ≤ x) (s : ℝ) : 0 ≤ feature c x s :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) h) (rpow_nonneg (le_max_right _ _) _)

/-- The scaled feature extends continuously to the endpoints. -/
lemma feature_cont (a : Safe c x) : Continuous (feature c x) := by
  rcases a with e|e
  · rw [e,show feature c 0 = (fun _ => 0) by ext; simp [feature]]
    exact continuous_const
  have h := continuous_rpow_const (by linarith only [e] : 0 ≤ c*x^2-1/2)
  exact continuous_const.mul (h.comp (continuous_id.max continuous_const))

/-- Compute the integral of two feature functions at nonzero coordinates. -/
lemma model (p : 0 < c) (a : 1 ≤ c*x^2) (b : 1 ≤ c*y^2) :
    (∫ s in (0:ℝ)..1, feature c x s * feature c y s) = coeff x y := by
  have e : 0 < c*(x^2+y^2) := by linarith only [a,b]
  have m : (∫ s in (0:ℝ)..1, feature c x s * feature c y s) =
      ∫ s in (0:ℝ)..1, 2*c*x*y*s^(c*(x^2+y^2)-1) := by
    apply intervalIntegral.integral_congr
    intro s h
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at h
    simp only [feature,max_eq_left h.1]
    rw [show c*(x^2+y^2)-1 = (c*x^2-1/2)+(c*y^2-1/2) by ring,
      rpow_add_of_nonneg h.1 (by linarith) (by linarith)]
    have g := sq_sqrt (by positivity : 0 ≤ 2*c)
    linear_combination x*y*s^(c*x^2-1/2)*s^(c*y^2-1/2) * g
  rw [m,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),
    sub_add_cancel,one_rpow,zero_rpow e.ne',sub_zero,coeff]
  have d : 0 < x^2+y^2 := pos_of_mul_pos_right e p.le
  field_simp

end

/-! costblock.tex, eq:embedded. Exact finite Gram representation for all spectra in a block test. -/
open MeasureTheory

/-- The feature integral also handles zero coordinates. -/
lemma pair_integral (p : 0 < c) (a : Safe c x) (b : Safe c y) :
    (∫ s in (0:ℝ)..1, feature c x s * feature c y s) = coeff x y := by
  rcases a with e|e
  · simp [e,feature,coeff]
  rcases b with d|d
  · simp [d,feature,coeff]
  exact model p e d

variable {I : Type}

/-- Choose one scale that makes every spectral coordinate safe. -/
theorem common_scale [Fintype I] (s : I → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, Safe c (s i) := by
  let c := ∑ i, ((s i)^2)⁻¹
  have h (i : I) : 0 ≤ ((s i)^2)⁻¹ := by positivity
  have p : 0 ≤ c := sum_nonneg (fun i _ => h i)
  refine ⟨1+c,by positivity,fun i => ?_⟩
  by_cases e : s i = 0
  · exact Or.inl e
  have f : ((s i)^2)⁻¹ ≤ c := single_le_sum (f := fun j => ((s j)^2)⁻¹)
    (fun j _ => h j) (mem_univ i)
  right
  calc
    1 = ((s i)^2)⁻¹ * (s i)^2 := (inv_mul_cancel₀ (pow_ne_zero _ e)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Finite quadrature rule with a scale for the feature representation. -/
structure Scheme extends Grid where
  scale : ℝ

/-- Require the rule to reproduce each pairwise overlap coefficient. -/
def Exact (Q : Scheme) (s : I → ℝ) : Prop :=
  ∀ i j, Q.avg (fun u => feature Q.scale (s i) u * feature Q.scale (s j) u) =
    coeff (s i) (s j)

/-- Construct a common exact finite representation of all pairwise overlaps. -/
theorem exact_scheme [Fintype I] (s : I → ℝ) : ∃ Q : Scheme, Exact Q s := by
  obtain ⟨c,p,a⟩ := common_scale s
  let f (u : ℝ) (ij : I × I) := feature c (s ij.1) u * feature c (s ij.2) u
  have d : Continuous f := continuous_pi fun ij =>
    (feature_cont (a ij.1)).mul (feature_cont (a ij.2))
  obtain ⟨n,w,z,r,l,m⟩ := finite_integral _ d.continuousOn
  refine ⟨⟨⟨n,z,w,l,r⟩,c⟩,fun i j => ?_⟩
  exact (m (i,j)).trans (pair_integral p (a i) (a j))

end Harmonic

/-! The common positive action in costblock.tex eq:embedded. -/
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

/-- Evaluate the feature function on a spectrum. -/
def filterOp (u : ℝ) := act a (fun i => feature Q.scale (eig a i) u)
/-- Multiply the spectral feature by the input. -/
def image (u : ℝ) := X * filterOp a Q u

/-- Average the sandwiches of the input effect by the feature operators. -/
def reduce (M : Op ι) :=
  ∑ j, Q.w j • (filterOp a Q (Q.node j) * M * filterOp a Q (Q.node j))

/-- Each feature operator is Hermitian. -/
lemma filter_star (u : ℝ) : (filterOp a Q u)ᴴ = filterOp a Q u := act_hermitian _ _

/-- The feature operator commutes with the input. -/
lemma filter_comm (u : ℝ) : filterOp a Q u * X = X * filterOp a Q u :=
  (fc_comm_x a (fun x => feature Q.scale x u)).eq

/-- Scalar feature multiplied by its spectral coordinate. -/
def level (x u : ℝ) := x * feature Q.scale x u

/-- Identify the weighted feature as a spectral multiplier. -/
lemma image_eq (u : ℝ) : image a Q u = act a (fun i => level Q (eig a i) u) := by
  have m : eig a * (fun i => feature Q.scale (eig a i) u) = (fun i => level Q (eig a i) u) :=
    rfl
  rw [← m,map_mul,act_eig]
  rfl

/-- The weighted feature operator is positive. -/
lemma image_nn (u : ℝ) : 0 ≤ image a Q u := by
  rw [image_eq,← map_zero (act a)]
  exact act_mono a fun i => mul_nonneg (eig_nonneg a i) (feature_nn (eig_nonneg a i) _)

/-- The weighted feature operator is Hermitian. -/
lemma image_star (u : ℝ) : (image a Q u)ᴴ = image a Q u :=
    (image_nn a Q u).posSemidef.isHermitian.eq

/-- The averaged sandwich preserves positivity. -/
lemma reduce_pos {M : Op ι} (p : 0 ≤ M) : 0 ≤ reduce a Q M :=
  sum_nonneg fun i _ => smul_nonneg (Q.pos i) (self_nn p (filter_star a Q _))

/-- The averaged sandwich preserves finite sums. -/
lemma reduce_sum (M : A → Op ι) :
    ∑ i, reduce a Q (M i) = reduce a Q (∑ i, M i) := by
  simp only [reduce,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  rw [sum_comm]

/-! costflow.tex. Subunitality at zero eigenvalues and the cross-entry formula (sec:flow). -/

/-- The diagonal overlap is at most one including the zero coordinate. -/
lemma coeff_diag (x : ℝ) : coeff x x ≤ 1 := by
  by_cases h : x = 0
  · norm_num [coeff,h]
  rw [coeff,div_le_iff₀ (by positivity)]
  exact le_of_eq (by ring)

/-- Clear the denominator in the harmonic coefficient. -/
lemma coeff_eq (x y : ℝ) : (x^2+y^2)*coeff x y = 2*x*y := by
  rcases (add_nonneg (sq_nonneg x) (sq_nonneg y)).eq_or_lt with a|a
  · have q : x = 0 := by nlinarith only [a,sq_nonneg y]
    rw [q]; simp [coeff]
  exact mul_div_cancel₀ _ a.ne'

/-- The feature reduction sends identity below itself. -/
lemma reduce_one (k : Exact Q (eig a)) : reduce a Q 1 ≤ 1 := by
  simp only [reduce,Matrix.mul_one,filterOp,← map_mul,← map_smul,← map_sum]
  rw [← map_one (act a)]
  apply act_mono
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.one_apply]
  exact (k i i).le.trans (coeff_diag _)

/-- Reducing the point measurement gives a feasible auxiliary action. -/
lemma valid (S : Scan F ι) (k : Exact Q (eig a)) :
    Flow.Valid (fun x i => reduce a Q ((S.M x).E i)) := by
  refine ⟨fun x i => reduce_pos a Q (mean_pos S x i),fun x => ?_⟩
  rw [reduce_sum,(S.M x).sum_eq_one]
  exact reduce_one a Q k

/-- In the eigenbasis reduction multiplies each block by its harmonic overlap. -/
lemma reduce_tile (k : Exact Q (eig a)) (M : Op ι) (i j : ι) :
    tile a a (reduce a Q M) i j = coeff (eig a i) (eig a j) • tile a a M i j := by
  rw [← k i j]
  unfold Block.tile reduce
  simp only [Grid.avg,Finset.sum_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul]
  apply sum_congr rfl
  intro r _
  rw [filterOp,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_act,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (act a _),act_mul,
    Matrix.mul_smul,← smul_smul,← smul_smul]

/-! costflow.tex eq:rightenergy. Solve the Sylvester equation on
all pairs of eigenspaces, including the double zero eigenspace. -/

/-- A left input factor acts by its block eigenvalue. -/
lemma tile_left (U : Op ι) (i j : ι) :
    tile a b (X*U) i j = eig a i • tile a b U i j := by
  rw [Block.tile,← Matrix.mul_assoc,mul_eig,Matrix.smul_mul,Matrix.smul_mul,Block.tile]

/-- A right input factor acts by its block eigenvalue. -/
lemma tile_right (U : Op ι) (i j : ι) :
    tile a b (U*Y) i j = eig b j • tile a b U i j := by
  rw [Block.tile,← Matrix.mul_assoc,Matrix.mul_assoc _ Y,eig_mul,Matrix.mul_smul,Block.tile]

/-- A matrix is determined by its spectral blocks. -/
lemma tile_ext {M N : Op ι} (g : ∀ i j, tile a b M i j = tile a b N i j) : M = N := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  rw [← Block.resolve a b]
  simp [tile_sub,g,sqF,dot,tr]

/-- The common positive action solves the Sylvester equation also on the kernel. -/
lemma sylvester (k : Exact Q (eig a)) (M : Op ι) :
    X*(X*reduce a Q M) + reduce a Q M*X*X = (2:ℝ) • (X*M*X) := by
  apply tile_ext a a
  intro i j
  have l (A B : Op ι) : tile a a (A+B) i j = tile a a A i j + tile a a B i j :=
    by simp only [Block.tile,Matrix.mul_add,Matrix.add_mul]
  have r (U : Op ι) : tile a a ((2:ℝ) • U) i j = (2:ℝ) • tile a a U i j :=
    by simp only [Block.tile,Matrix.mul_smul,Matrix.smul_mul]
  rw [l,r,tile_left,tile_left,tile_right,tile_right,tile_right,tile_left,reduce_tile a Q k]
  simp only [smul_smul,← add_smul]
  exact congrArg (fun t : ℝ => t • tile a a M i j) (by
    linarith only [coeff_eq (eig a i) (eig a j)])

end Harmonic

end Grove

end MIPStar.GapFormal.ScalePrice

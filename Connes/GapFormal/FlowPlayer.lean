import Connes.GapFormal.FlowStart
import Connes.GapFormal.PromptIncidence

/-! costreuse.tex eq:returncost. The two reserve functions share
one Lipschitz budget and one pointwise square. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
open Penalty

variable {x y r : ℝ}

/-- Taking positive parts is monotone and contracts ordered differences. -/
lemma max_gap (a : y ≤ x) :
    0 ≤ max x 0 - max y 0 ∧ max x 0 - max y 0 ≤ x-y := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_right _ a)
  rcases le_total 0 y with h|h
  · rw [max_eq_left h,max_eq_left (h.trans a)]
  · rw [max_eq_right h,sub_zero]
    exact max_le (by linarith) (sub_nonneg.mpr a)

/-- The second penalty has slope bounded by the expansion factor. -/
lemma second_gap (a : x ≤ y) :
    0 ≤ second y-second x ∧ second y-second x ≤ stretch*(y-x) := by
  obtain ⟨h,k⟩ := max_gap (sub_le_sub_left a β)
  have g := max_gap (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) stretch_pos.le) β)
  exact ⟨g.1,g.2.trans (by linarith only [mul_le_mul_of_nonneg_left k stretch_pos.le])⟩

/-- Share the squared difference between both penalties for ordered inputs. -/
lemma ordered_gap (a : x ≤ y) :
    (first x-first y)^2+decay*(second x-second y)^2 ≤ (x-y)^2 := by
  have l : 0 ≤ first x-first y := (max_gap (sub_le_sub_left a 1)).1
  obtain ⟨r,s⟩ := second_gap a
  have e : first x-first y+(second y-second x)/stretch ≤ y-x := by
    rcases le_or_gt 1 x with h|h
    · rw [first,first,max_eq_right (sub_nonpos.mpr h),
        max_eq_right (sub_nonpos.mpr (h.trans a)),sub_self,zero_add,div_le_iff₀ stretch_pos]
      rwa [mul_comm]
    · rw [second_zero h.le,sub_zero,first,max_eq_left (sub_nonneg.mpr h.le)]
      rcases le_total y 1 with g|g
      · rw [second_zero g,first,max_eq_left (sub_nonneg.mpr g),zero_div]
        linarith
      · have q := (second_gap g).2
        rw [second_zero le_rfl,sub_zero,mul_comm] at q
        rw [first,max_eq_right (sub_nonpos.mpr g)]
        linarith only [(div_le_iff₀ stretch_pos).mpr q]
  have m := div_nonneg r stretch_pos.le
  have z := pow_le_pow_left₀ (add_nonneg l m) e 2
  have t : (first x-first y)^2+((second y-second x)/stretch)^2 ≤ (y-x)^2 :=
    by linarith only [z,mul_nonneg l m]
  rw [div_pow,div_eq_mul_one_div] at t
  rw [decay]
  linarith only [t]

/-- The two penalties satisfy a joint Lipschitz bound in either order. -/
theorem paired_lip (x y : ℝ) :
    (first x-first y)^2+decay*(second x-second y)^2 ≤ (x-y)^2 := by
  rcases le_total x y with h|h
  · exact ordered_gap h
  · linarith only [ordered_gap h]

/-! Square payment at both penalties. -/

/-- The immediate square and discounted second slack share the initial square. -/
theorem paired_square (x : ℝ) : first x^2+decay*(β-second x)^2 ≤ (β-x)^2 := by
  rcases le_or_gt x 1 with a|a
  · rw [second_zero a,first,max_eq_left (sub_nonneg.mpr a)]
    norm_num [β,stretch,decay]
    linarith only [a]
  rw [first,max_eq_right (sub_nonpos.mpr a.le),zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
  have h : β-second x ≤ stretch*max (β-x) 0 :=
    sub_le_comm.mp (le_max_left _ _)
  have f := pow_le_pow_left₀ (sub_nonneg.mpr (second_le x)) h 2
  rw [mul_pow] at f
  rw [decay,one_div,inv_mul_le_iff₀ (pow_pos stretch_pos 2)]
  refine f.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rcases le_total 0 (β-x) with g|g
  · rw [max_eq_left g]
  rw [max_eq_right g]
  simpa using sq_nonneg (β-x)

/-- The energy coefficient covers the immediate cost. -/
lemma energyRate_ge (μ : Insertion) : ce ≤ energyRate μ :=
  add_le_add (div_le_div_of_nonneg_right μ.property.1 (by norm_num [θ])) le_rfl

lemma spend_energy (μ : Insertion) : spend*lam ≤ energyRate μ :=
  le_trans (by norm_num [spend,lam,ce,mult,z,θ] : spend*lam ≤ ce) (energyRate_ge μ)

/-- The variance coefficient covers the immediate price. -/
lemma spend_price : θ*spend*lam ≤ c₀/f₀ := by
  norm_num [spend,lam,θ,c₀,f₀,β]

end Flow

/-! costreuse.tex, the joint energy payment. Commutators for scalar
functional calculus, including pairs of different eigenbases (sec:reuse). -/
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable (μ : Insertion)

section
open BridgeLift Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

section
variable (U : Op ι)

/-- Sum of squared commutators with all outcome projectors. -/
def motion (P : Projectors A ι) (X : Op ι) :=
  ∑ i, sqF (X*P.E i-P.E i*X)

/-- The commutator sum is twice the energy lost by pinching. -/
lemma motion_eq (P : Projectors A ι) (e : Xᴴ = X) :
    motion P X = 2*(tr (X*X)-tr (X*pinch P X)) := by
  have g (i : A) : dot (X*P.E i) (P.E i*X) = tr (X*(P.E i*X*P.E i)) := by
    rw [dot,conjTranspose_mul,e,(orth P i).star,← Matrix.mul_assoc,rotate _ X]
  simp only [motion,diff,sum_sub_distrib,sum_add_distrib,resolve_r,resolve_l,g,
    ← Finset.mul_sum,← tr_sum,pinch]
  rw [sqF,dot,e]
  ring

/-- A commutator of spectral functions acts by a scalar difference on each block. -/
lemma fc_tile (f g : ℝ → ℝ) (i j : ι) :
    tile a b (fc a f*U-U*fc b g) i j =
      (f (eig a i) - g (eig b j)) • tile a b U i j := by
  rw [tile_sub]
  change (basis a).E i * (act a (f ∘ eig a)*U) * (basis b).E j -
    (basis a).E i * (U*act b (g ∘ eig b)) * (basis b).E j = _
  rw [← Matrix.mul_assoc,mul_act,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc _ U,
    Matrix.mul_assoc _ (act b _) ((basis b).E j),act_mul,Matrix.mul_smul,sub_smul]
  rfl

/-- The two transformed commutators share the untransformed squared norm. -/
lemma comm_budget :
    sqF (fc a first*U-U*fc b first) + decay*sqF (fc a second*U-U*fc b second) ≤
      sqF (X*U-U*Y) := by
  rw [← Block.resolve a b,← Block.resolve a b (fc a second*U-U*fc b second),
    ← Block.resolve a b (X*U-U*Y)]
  simp only [Finset.mul_sum,← sum_add_distrib,fc_tile,tile_comm,Block.sq_scale,← mul_assoc,
    ← add_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (paired_lip (eig a i) (eig b j)) (sqF_nn _)

end

/-! Composition in finite spectral calculus and the two test operators
in costreuse.tex. The outer function need only be defined on the spectrum (sec:reuse). -/

/-- Compose spectral functions on a positive intermediate operator. -/
lemma fc_comp (f : ℝ → ℝ) (g : 0 ≤ fc a f) (u : ℝ → ℝ) :
    fc g u = fc a (u ∘ f) := by
  have m (i : ι) :
      (basis a).E i * fc g u = (basis a).E i * fc a (u ∘ f) := by
    rw [fc_point g u (a := f (eig a i)) (mul_act a i (f ∘ eig a))]
    exact (mul_act a i ((u ∘ f) ∘ eig a)).symm
  rw [← Matrix.one_mul (fc g u),← Matrix.one_mul (fc a (u ∘ f)),← (basis a).sum]
  exact (Matrix.sum_mul ..).trans ((sum_congr rfl fun i _ => m i).trans
    (Matrix.sum_mul ..).symm)

/-- The first penalty operator is positive. -/
lemma fc_first : 0 ≤ fc a first := by
  rw [← map_zero (fc a)]
  exact fc_le a fun i => first_pos _

/-- The second penalty operator is positive. -/
lemma fc_second : 0 ≤ fc a second := by
  rw [← map_zero (fc a)]
  exact fc_le a fun i => second_pos _

/-- The second penalty is below the scalar upper price. -/
lemma second_box : fc a second ≤ β • (1:Op ι) := by
  rw [← map_one (fc a),← map_smul]
  apply fc_le
  intro i
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  exact second_le _

/-- The first penalty agrees with the untruncated deficit on its support. -/
lemma first_support : (1-X)*fc a first = fc a first*fc a first := by
  have e : (1-id : ℝ → ℝ)*first = first*first := by
    funext s
    change (1-s)*max (1-s) 0 = max (1-s) 0*max (1-s) 0
    rcases le_total (1-s) 0 with h|h
    · simp [max_eq_right h]
    rw [max_eq_left h]
  simpa only [map_mul,map_sub,map_one,fc_id] using congrArg (fc a) e

end

/-! costreuse.tex. Energy payment by the joint Lipschitz bound (sec:reuse). -/
section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {X : Op ι} (a : 0 ≤ X)

/-- The average commutator sum is twice the pinching energy. -/
lemma motion_avg (h : Xᴴ = X) :
    readings S (fun P => motion P X) = 2*energy S X := by
  simp only [readings,motion_eq _ h,Draw.scale,Draw.sub,Draw.const,energy,
    D,← m_left,mixed_trace]

/-- Pinching energy is nonnegative. -/
lemma energy_nn (h : Xᴴ = X) : 0 ≤ energy S X := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
  rw [← motion_avg S h]
  exact Draw.nn _ fun _ => Draw.nn _ fun _ => sum_nonneg fun _ _ => sqF_nn _

omit [Nonempty F] in
/-- The two penalty commutators share one motion bound. -/
lemma motion_share (P : Projectors F ι) :
    motion P (fc a first) + decay*motion P (fc a second) ≤ motion P X := by
  simp only [motion,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => comm_budget a a (P.E i)

/-- Both penalty energies fit the original energy budget. -/
lemma energy_share :
    energy S (fc a first) + decay*energy S (fc a second) ≤ energy S X := by
  have e := readings_mono S (fun P => motion_share a P)
  have h : ∀ (f g : Projectors F ι → ℝ), readings S (fun P => f P + decay*g P) =
      readings S f + decay*readings S g := by
    intros; simp only [readings,Draw.add,Draw.scale]
  rw [h,motion_avg S (fc_herm a first),motion_avg S (fc_herm a second),
    motion_avg S a.posSemidef.isHermitian.eq] at e
  linarith only [e]

end

/-! Reserve inequality and gain recursion under the trace (sec:reuse). -/
section
open BridgeLift Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Penalty

/-- Scalar slack below the affine slope. -/
def complement : ℝ → ℝ := β • (1:ℝ → ℝ) - id

/-- Evaluate the scalar slack at one point. -/
lemma complement_at (x : ℝ) : complement x = β-x := by
  simp [complement]

/-- Applying the scalar slack after a spectral function gives the operator slack. -/
lemma slack_fc (f : ℝ → ℝ) :
    fc a (complement ∘ f) = slack (fc a f) := by
  have h : complement ∘ f = β • (1:ℝ → ℝ) - f := rfl
  rw [h,map_sub,map_smul,map_one,slack]

/-- Bound the sum of the two reserved squares in operator order. -/
lemma reserve_order :
    fc a first * fc a first + decay • (slack (fc a second) * slack (fc a second)) ≤
      slack X * slack X := by
  have e : fc a (first*first + decay • ((complement ∘ second)*(complement ∘ second))) ≤
      fc a (complement*complement) := by
    apply fc_le
    intro i
    simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      complement_at]
    simpa only [pow_two] using paired_square (eig a i)
  rw [map_add,map_mul,map_smul,map_mul,slack_fc,map_mul] at e
  have h : fc a complement = slack X := by rw [complement,map_sub,map_smul,map_one,fc_id,slack]
  rwa [h] at e

/-- Trace the reserve inequality against the price. -/
lemma reserve_price {P : Op ι} (h : 0 ≤ P) :
    tr (P*(fc a first*fc a first)) + decay*cost P (fc a second) ≤ cost P X := by
  have e := bound_right (reserve_order a) h
  rw [Matrix.mul_add,Matrix.mul_smul,tr_add,tr_smul] at e
  exact e

include a in
/-- Separate the clipped reward and retained deficit in the spectral gain. -/
lemma cash_eq : spectral (gainAt μ) X =
    spectral clipped X - (μ.val/(2*θ))*spectral deficit X := by
  have e : gainAt μ = clipped - (μ.val/(2*θ)) • deficit := rfl
  rw [spectral_eq a,spectral_eq a,spectral_eq a,e,map_sub,map_smul,tr_sub,tr_smul]

/-- Lift the scalar return bound to a trace inequality. -/
lemma reward_return :
    spectral clipped X ≤ spend*tr ((1-X)*(fc a first*fc a first)) +
      decay*spectral (gainAt μ) (fc a second) := by
  have e : fc a clipped ≤ fc a (spend • (first*first*first) + decay • (gainAt μ ∘ second)) := by
    apply fc_le
    intro i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
      pow_succ,pow_zero,one_mul] using return_scalar μ (eig a i)
  rw [spectral_eq a clipped,spectral_eq (fc_second a) (gainAt μ),
    fc_comp a second (fc_second a) (gainAt μ),← Matrix.mul_assoc (1-X),first_support a]
  apply le_trans (mono e)
  rw [map_add,map_smul,map_smul,map_mul,map_mul,tr_add,tr_smul,tr_smul]

end

/-! costreuse.tex, returning from a stopped penalty to the second penalty (sec:reuse). -/
section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section
variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "First" => (fc a first)
local notation "Second" => (fc a second)

section

/-- Require the price operator to cover the weighted primary variance. -/
def Covers (P : Op ι) := (θ*spend*lam) • C₁ ≤ P

/-- A price covering variance is positive. -/
lemma covers_pos (h : Covers S P) : 0 ≤ P :=
  (smul_nonneg (mul_nonneg (mul_nonneg θ_pos.le spend_pos.le) lam_pos.le)
    (Player.primary_pos S)).trans h

/-- Charge a stopped penalty to energy and the price operator. -/
lemma stop_price (h : Covers S P) (k : Stopped S T) (b : 0 ≤ Y) :
    θ*spend*tr ((1-T)*(Y*Y)) ≤ θ*energyRate μ*energy S Y + tr (P*(Y*Y))/2 := by
  have e := mul_le_mul_of_nonneg_left (Stopped.test S T Y k b)
    (mul_nonneg θ_pos.le spend_pos.le)
  have v := bound_left h (square_pos b.posSemidef.isHermitian.eq)
  rw [Matrix.smul_mul,tr_smul] at v
  have f := mul_le_mul_of_nonneg_right (spend_energy μ)
    (mul_nonneg θ_pos.le (energy_nn S b.posSemidef.isHermitian.eq))
  linarith only [e,v,f]

include a in
/-- Bound the corrected gain after costs by the potential. -/
lemma cash_paid (P : Op ι) :
    θ*spectral (gainAt μ) T - cost P T/2 - θ*energyRate μ*energy S T ≤ potential μ S P T := by
  rw [cash_eq μ a,potential]
  have e : θ*(μ.val/(2*θ)) = μ.val/2 := by norm_num [θ]; ring
  rw [mul_sub,← mul_assoc θ (μ.val/(2*θ)),e]
  linarith only [mul_le_mul_of_nonneg_left (correction_le S a)
    (div_nonneg (rate_pos μ).le (by norm_num : (0:ℝ)≤2))]

/-- Control the potential at a stopped penalty by the discounted second potential. -/
theorem transfer (h : Covers S P) (k : Stopped S T) :
    potential μ S P T ≤ decay*potential μ S P Second := by
  have e := mul_le_mul_of_nonneg_left (reward_return μ a) θ_pos.le
  have c := stop_price μ S h k (fc_first a)
  have g := reserve_price a (covers_pos S h)
  have m := mul_le_mul_of_nonneg_left (energy_share S a)
    (mul_nonneg θ_pos.le (ce_pos.le.trans (energyRate_ge μ)))
  have d := mul_nonneg (by have := rate_pos μ; positivity : 0 ≤ μ.val/2) (correction_nn S T a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cash_paid μ S (fc_second a) P) decay_pos.le)
  rw [potential]
  linarith only [e,c,g,m,d]

end

variable {μ}

/-! Nonpositivity of the maximum, including zero-dimensional
input. An arbitrarily small positive linear perturbation forces stopping. -/

/-- The compact maximum argument forces the potential to be nonpositive (sec:reuse). -/
theorem nonpositive (h : Covers S P) (j : Sufficient μ S P) (d : T ∈ domain ι) :
    potential μ S P T ≤ 0 := by
  by_contra! r
  obtain ⟨η,p,u,_⟩ := small_two (mul_pos (sub_pos.mpr decay_lt) r)
    (by norm_num : (0:ℝ)<1) (radius ι) 0
  obtain ⟨X,x,m⟩ := exists_max μ S P η
  have k : Stopped S X := stop (covers_pos S h) j x p m
  have c := transfer μ S x.1 h k
  have l := in_domain (fc_second x.1) (second_box x.1)
  have f : potential μ S P T ≤ objective μ S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive d.1))).trans (m d)
  have g : potential μ S P (fc x.1 second) ≤ objective μ S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive l.1))).trans (m l)
  have w := mul_le_mul_of_nonneg_left g decay_pos.le
  have z := mul_le_mul_of_nonneg_left f (sub_pos.mpr decay_lt).le
  have q := mul_le_mul_of_nonneg_left (domain_bound x) p.le
  unfold objective at w z
  linarith only [u,c,w,z,q]

include a in
/-- Deduce the gain bound for every positive penalty below the scalar cap (sec:reuse). -/
theorem base_bound (h : Covers S P) (j : Sufficient μ S P) (d : T ≤ β • (1:Op ι)) :
    θ*spectral (gainAt μ) T ≤ cost P T/2 + θ*energyRate μ*energy S T := by
  linarith only [cash_paid μ S a P,nonpositive S h j (in_domain a d)]

end

/-! costreuse.tex at the ramp's initial penalty, using the retained
gain from costrest.tex (sec:reuse). -/
section
variable {X : Op ι} (a : 0 ≤ X) (b : X ≤ 1)

/-- Initial penalty associated with a normalized ramp cutoff. -/
def initial (X : Op ι) := β • (1-X)

/-- The affine slope is positive. -/
lemma beta_pos : 0 < β := by norm_num [β]

/-- The initial penalty of a contraction is positive. -/
lemma initial_pos (b : X ≤ 1) : 0 ≤ initial X :=
  smul_nonneg beta_pos.le (sub_nonneg.mpr b)

include a in
/-- The initial penalty lies below the scalar cap. -/
lemma initial_upper : initial X ≤ β • (1:Op ι) :=
  smul_le_smul_of_nonneg_left (sub_le_self _ a) beta_pos.le

/-- Pinching energy scales quadratically. -/
lemma scale_energy (X : Op ι) (r : ℝ) : energy S (r • X) = r^2*energy S X := by
  have g : D S (r • X) = r • D S X := by
    simp only [D,pinch,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,m_scale]
  rw [energy,g,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    tr_smul,tr_smul,tr_smul,tr_smul,energy]
  ring

/-- Compute the energy of the initial penalty. -/
lemma energy_initial (X : Op ι) : energy S (initial X) = β^2*energy S X := by
  have e : energy S 1 = 0 := by rw [energy,D_one,sub_self]
  have f : energyPair S 1 X = 0 := by
    rw [energyPair,Matrix.mul_sub,tr_sub,← D_trace,D_one,sub_self]
  have h := energy_shift S 1 X (-1)
  rw [neg_one_smul,← sub_eq_add_neg,e,f] at h
  rw [initial,scale_energy,h]
  ring

/-- Compute the quadratic price of the initial penalty. -/
lemma cost_initial (P X : Op ι) : cost P (initial X) = β^2*tr (P*X^2) := by
  have f : slack (initial X) = β • X := by
    rw [slack,initial,smul_sub,sub_sub_cancel]
  simp only [cost,f,pow_two,Matrix.smul_mul,Matrix.mul_smul,tr_smul]
  ring

include b in
/-- The initial corrected gain covers the ramp reward. -/
lemma reward_initial : Ramp.reward a ≤ spectral cash (initial X) := by
  let f : ℝ → ℝ := β • (1-id : ℝ → ℝ)
  have h : fc a f = initial X := by
    unfold f
    rw [map_smul,map_sub,map_one,fc_id,initial]
  have p : 0 ≤ fc a f := by rw [h]; exact initial_pos b
  rw [← h,spectral_eq p,fc_comp,Ramp.reward]
  apply mono
  apply fc_le
  intro i
  have q : Penalty.affine (BridgeLift.eig a i) = 1 - f (BridgeLift.eig a i) := by
    simp only [f,Penalty.affine,Pi.smul_apply,Pi.sub_apply,Pi.one_apply,id_eq,smul_eq_mul]
    ring
  rw [Function.comp_apply,q,Function.comp_apply]
  exact retained_le _

end

/-! costreuse.tex eq:returnflow and costrest.tex. Reduction to the
single-insertion joint point inequality, with explicit source charge. -/

/-- Deduce the static inequality from coverage and the local insertion bound. -/
theorem fixed_charge {K : Op ι} (p : Covers S (Ramp.priceOp S K))
    (j : Sufficient ordinaryRate S (Ramp.priceOp S K)) : Ramp.Static S K := by
  intro X a b
  apply le_trans (reward_initial a b)
  apply le_of_mul_le_mul_left _ θ_pos
  have e := base_bound S (initial_pos b) p j (initial_upper a)
  rw [show gainAt ordinaryRate = cash from rfl,show energyRate ordinaryRate = ce from rfl,
    cost_initial,energy_initial] at e
  rw [Ramp.digest]
  norm_num [θ] at e ⊢
  linarith only [e]

/-- The geometric inverse dominates its positive input. -/
lemma reserve_lower {X : Op ι} (h : 0 ≤ X) : X ≤ resol S X := by
  have e := step_resol S X
  rw [step_eq] at e
  exact e.ge.trans (sub_le_self _ (smul_nonneg alpha_pos.le (L_pos S _ (resol_pos S h))))

end

/-! Lower bounds for the price of a decoder player (sec:reuse). -/
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))

/-- The normalizing price is positive. -/
lemma f_pos : 0 < f₀ := by norm_num [f₀,β,lam]
/-- The variance price is positive. -/
lemma c_pos : 0 < c₀ := by norm_num [c₀]
/-- The coefficient of successful labels is positive. -/
lemma kappa_pos : 0 < κ₀ := by norm_num [κ₀]

/-- Lower bound the price by primary variance and propagated success. -/
theorem price_floor :
    (c₀/f₀) • C₁ + (θ*κ₀) • resol S m.good ≤ P₁ := by
  have e : c₀ • C₁ + G₀ • resol S m.good ≤ resol S (chargeOp m) := by
    rw [chargeOp,map_add,map_add,map_smul,map_smul,map_smul]
    refine add_le_add (le_add_of_le_of_nonneg ?_ ?_) le_rfl
    · exact smul_le_smul_of_nonneg_left (reserve_lower S (Player.primary_pos S)) c_pos.le
    · exact smul_nonneg half_price (resol_pos S (leaked_pos S))
  rw [Ramp.price_eq]
  refine le_trans (le_of_eq ?_) (smul_le_smul_of_nonneg_left e
    (div_nonneg zero_le_one f_pos.le))
  rw [smul_add,smul_smul,smul_smul,
    show 1/f₀*c₀ = c₀/f₀ by ring,
    show 1/f₀*G₀ = θ*κ₀ by norm_num [f₀,lam,β,G₀,θ,F₀,κ₀]]

/-- The decoder price covers the required variance. -/
lemma covers : Covers S P₁ :=
  (smul_le_smul_of_nonneg_right spend_price (Player.primary_pos S)).trans
    ((le_add_of_nonneg_right (smul_nonneg (mul_pos θ_pos kappa_pos).le
      (resol_pos S m.good_pos))).trans (price_floor m))

/-- Obtain the static bound for the decoder from the local insertion bound. -/
theorem player_static (h : Sufficient ordinaryRate S P₁) : Ramp.Static S (chargeOp m) :=
  fixed_charge S (covers m) h

end Flow

end Grove
end MIPStar.GapFormal.ScalePrice

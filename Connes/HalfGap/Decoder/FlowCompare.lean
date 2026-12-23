import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.FlowPenalty
import Connes.HalfGap.Decoder.FlowSlope
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptMove
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costreuse.tex eq:returnscalar in the penalty variable. -/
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

/-- Cover the cubic on the left using both the immediate and discounted terms (eq:returnscalar). -/
lemma return_left (a : x ≤ 1) :
    cubic x ≤ spend*first x^3+decay*cash (second x) := by
  have e := sub_nonneg.mpr a
  rw [second_zero a,cubic_of_le a,first,max_eq_left e]
  exact return_pos e

/-- Cover the cubic on the right by the discounted term alone (eq:returnscalar). -/
lemma return_right (a : 1 ≤ x) : cubic x ≤ decay * cash (second x) := by
  rcases le_total (165/100) x with h|h
  · exact (return_far h).trans (mul_nonneg decay_pos.le (cash_pos (second_pos x)))
  have e : 0 ≤ β-x := by norm_num [β]; linarith only [h]
  rw [cubic_of_ge a,second,max_eq_left e]
  change negSide (x-1) ≤ decay*cash (max (turnAt x) 0)
  rcases le_total (turnAt x) 0 with c|c
  · rw [max_eq_right c]
    exact return_neg (sub_nonneg.mpr a)
  · rw [max_eq_left c]
    exact turn_cash c h

/-- The two terms together pay for the clipped cubic on the full range (eq:returnscalar). -/
theorem return_scalar (x : ℝ) :
    clipped x ≤ spend*first x^3+decay*cash (second x) := by
  have p := mul_nonneg spend_pos.le (pow_nonneg (first_pos x) 3)
  refine max_le ?_ (add_nonneg p (mul_nonneg decay_pos.le (cash_pos (second_pos x))))
  rcases le_total x 1 with h|h
  · exact return_left h
  · exact (return_right h).trans (le_add_of_nonneg_left p)

/-- The energy coefficient covers the immediate cost (eq:returncost). -/
lemma spend_energy : spend*lam ≤ ce := by norm_num [spend,lam,ce,mult,z,θ]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex. Energy payment by the joint Lipschitz bound. -/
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
variable {X : Op ι} (a : 0 ≤ X)

/-- The average commutator sum is twice the pinching energy (sec:reuse). -/
lemma motion_avg (h : Xᴴ = X) :
    readings S (fun P => motion P X) = 2*energy S X := by
  simp only [readings,motion_eq _ h,Draw.scale,Draw.sub,Draw.const,energy,
    D,← m_left,mixed_trace]

/-- Pinching energy is nonnegative (sec:reuse). -/
lemma energy_nn (h : Xᴴ = X) : 0 ≤ energy S X := by
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
  rw [← motion_avg S h]
  exact Draw.nn _ fun _ => Draw.nn _ fun _ => sum_nonneg fun _ _ => sqF_nn _

/-- Both penalty energies fit the original energy budget (sec:reuse). -/
lemma energy_share :
    energy S (fc a first) + decay*energy S (fc a second) ≤ energy S X := by
  have e := readings_mono S (fun P => motion_share a P)
  have h : ∀ (f g : Projectors F ι → ℝ), readings S (fun P => f P + decay*g P) =
      readings S f + decay*readings S g := by
    intros; simp only [readings,Draw.add,Draw.scale]
  rw [h,motion_avg S (fc_herm a first),motion_avg S (fc_herm a second),
    motion_avg S a.posSemidef.isHermitian.eq] at e
  linarith only [e]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex. Reserve inequality and gain recursion under the trace. -/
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
open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)
open Penalty

include a in
/-- Separate the clipped reward and retained deficit in the spectral gain (sec:reuse). -/
lemma cash_eq : spectral cash X =
    spectral clipped X - Penalty.fee*spectral deficit X := by
  have e : cash = clipped - Penalty.fee • deficit := rfl
  rw [spectral_eq a,spectral_eq a,spectral_eq a,e,map_sub,map_smul,tr_sub,tr_smul]

/-- Lift the scalar return bound to a trace inequality (sec:reuse). -/
lemma reward_return :
    spectral clipped X ≤ spend*tr ((1-X)*(fc a first*fc a first)) +
      decay*spectral cash (fc a second) := by
  have e : fc a clipped ≤ fc a (spend • (first*first*first) + decay • (cash ∘ second)) := by
    apply fc_le
    intro i
    simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
      pow_succ,pow_zero,one_mul] using return_scalar (eig a i)
  rw [spectral_eq a,spectral_eq (fc_second a),fc_comp,← Matrix.mul_assoc,first_support]
  apply le_trans (mono e)
  rw [map_add,map_smul,map_smul,map_mul,map_mul,tr_add,tr_smul,tr_smul]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex, returning from a stopped penalty to the second penalty. -/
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
variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "Second" => (fc a second)

/-- Require the price operator to cover the weighted primary variance (sec:reuse). -/
def Covers (P : Op ι) := (θ*spend*lam) • C₁ ≤ P

/-- A price covering variance is positive (sec:reuse). -/
lemma covers_pos (h : Covers S P) : 0 ≤ P :=
  (smul_nonneg (mul_nonneg (mul_nonneg θ_pos.le spend_pos.le) lam_pos.le)
    (Player.primary_pos S)).trans h

/-- Charge a stopped penalty to energy and the price operator (sec:reuse). -/
lemma stop_price (h : Covers S P) (k : Stopped S T) (b : 0 ≤ Y) :
    θ*spend*tr ((1-T)*(Y*Y)) ≤ θ*ce*energy S Y + tr (P*(Y*Y))/2 := by
  have e := mul_le_mul_of_nonneg_left (Stopped.test S T Y k b)
    (mul_nonneg θ_pos.le spend_pos.le)
  have v := bound_left h (square_pos b.posSemidef.isHermitian.eq)
  rw [Matrix.smul_mul,tr_smul] at v
  have f := mul_le_mul_of_nonneg_right spend_energy
    (mul_nonneg θ_pos.le (energy_nn S b.posSemidef.isHermitian.eq))
  linarith only [e,v,f]

include a in
/-- Bound the corrected gain after costs by the potential (sec:reuse). -/
lemma cash_paid (P : Op ι) :
    θ*spectral cash T - cost P T/2 - θ*ce*energy S T ≤ potential S P T := by
  rw [cash_eq a,potential]
  have e : θ*Penalty.fee = mult/2 := by norm_num [Penalty.fee,mult,θ]
  rw [mul_sub,← mul_assoc θ Penalty.fee,e]
  linarith only [mul_le_mul_of_nonneg_left (correction_le S a)
    (div_nonneg mult_pos.le (by norm_num : (0:ℝ)≤2))]

/-- Control the potential at a stopped penalty by the discounted second potential (sec:reuse). -/
theorem transfer (h : Covers S P) (k : Stopped S T) :
    potential S P T ≤ decay*potential S P Second := by
  have e := mul_le_mul_of_nonneg_left (reward_return a) θ_pos.le
  have c := stop_price S h k (fc_first a)
  have g := reserve_price a (covers_pos S h)
  have m := mul_le_mul_of_nonneg_left (energy_share S a) (mul_nonneg θ_pos.le ce_pos.le)
  have d := mul_nonneg (by norm_num [mult] : 0 ≤ mult/2) (correction_nn S T a)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cash_paid S (fc_second a) P) decay_pos.le)
  rw [potential]
  linarith only [e,c,g,m,d]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex. Nonpositivity of the maximum, including zero-dimensional
input. An arbitrarily small positive linear perturbation forces stopping. -/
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
variable {P T Y : Op ι} (a : 0 ≤ T)

/-- The compact maximum argument forces the potential to be nonpositive (sec:reuse). -/
theorem nonpositive (h : Covers S P) (j : Sufficient S P) (d : T ∈ domain ι) :
    potential S P T ≤ 0 := by
  by_contra! r
  obtain ⟨η,p,u,_⟩ := small_two (mul_pos (sub_pos.mpr decay_lt) r)
    (by norm_num : (0:ℝ)<1) (radius ι) 0
  obtain ⟨X,x,m⟩ := exists_max S P η
  have k : Stopped S X := stop (covers_pos S h) j x p m
  have c := transfer S x.1 h k
  have l := in_domain (fc_second x.1) (second_box x.1)
  have f : potential S P T ≤ objective S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive d.1))).trans (m d)
  have g : potential S P (fc x.1 second) ≤ objective S P η X :=
    (le_add_of_nonneg_right (mul_nonneg p.le (positive l.1))).trans (m l)
  have w := mul_le_mul_of_nonneg_left g decay_pos.le
  have z := mul_le_mul_of_nonneg_left f (sub_pos.mpr decay_lt).le
  have q := mul_le_mul_of_nonneg_left (domain_bound x) p.le
  unfold objective at w z
  linarith only [u,c,w,z,q]

include a in
/-- Deduce the gain bound for every positive penalty below the scalar cap (sec:reuse). -/
theorem base_bound (h : Covers S P) (j : Sufficient S P) (d : T ≤ β • (1:Op ι)) :
    θ*spectral cash T ≤ cost P T/2 + θ*ce*energy S T := by
  linarith only [cash_paid S a P,nonpositive S h j (in_domain a d)]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex at the ramp's initial penalty, using the retained
gain from costrest.tex. -/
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
variable {X : Op ι} (a : 0 ≤ X) (b : X ≤ 1)

/-- Pinching energy scales quadratically (sec:reuse). -/
lemma scale_energy (X : Op ι) (r : ℝ) : energy S (r • X) = r^2*energy S X := by
  have g : D S (r • X) = r • D S X := by
    simp only [D,pinch,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,m_scale]
  rw [energy,g,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    tr_smul,tr_smul,tr_smul,tr_smul,energy]
  ring

/-- Compute the energy of the initial penalty (sec:reuse). -/
lemma energy_initial (X : Op ι) : energy S (initial X) = β^2*energy S X := by
  have e : energy S 1 = 0 := by rw [energy,D_one,sub_self]
  have f : energyPair S 1 X = 0 := by
    rw [energyPair,Matrix.mul_sub,tr_sub,← D_trace,D_one,sub_self]
  have h := energy_shift S 1 X (-1)
  rw [neg_one_smul,← sub_eq_add_neg,e,f] at h
  rw [initial,scale_energy,h]
  ring

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex eq:returnflow and costrest.tex. Reduction to the
single-insertion joint point inequality, with explicit source charge. -/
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

/-- Deduce the static inequality from coverage and the local insertion bound (eq:returnflow). -/
theorem fixed_charge {K : Op ι} (p : Covers S (Ramp.priceOp S K))
    (j : Sufficient S (Ramp.priceOp S K)) : Ramp.Static S K := by
  intro X a b
  apply le_trans (reward_initial a b)
  apply le_of_mul_le_mul_left _ θ_pos
  have e := base_bound S (initial_pos b) p j (initial_upper a)
  rw [cost_initial,energy_initial] at e
  rw [Ramp.digest]
  norm_num [θ] at e ⊢
  linarith only [e]

/-- The geometric inverse dominates its positive input (eq:returnflow). -/
lemma reserve_lower {X : Op ι} (h : 0 ≤ X) : X ≤ resol S X := by
  have e := step_resol S X
  rw [step_eq] at e
  exact e.ge.trans (sub_le_self _ (smul_nonneg alpha_pos.le (L_pos S _ (resol_pos S h))))

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex. Lower bounds for the price of a decoder player. -/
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
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))

/-- Lower bound the price by primary variance and propagated success (sec:reuse). -/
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

/-- The decoder price covers the required variance (sec:reuse). -/
lemma covers : Covers S P₁ :=
  (smul_le_smul_of_nonneg_right spend_price (Player.primary_pos S)).trans
    ((le_add_of_nonneg_right (smul_nonneg (mul_pos θ_pos kappa_pos).le
      (resol_pos S m.good_pos))).trans (price_floor m))

/-- Obtain the static bound for the decoder from the local insertion bound (sec:reuse). -/
theorem player_static (h : Sufficient S P₁) : Ramp.Static S (chargeOp m) :=
  fixed_charge S (covers m) h

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:split and costwhole.tex. Use the least common
cost for each positive test, with a feasible witness at every test. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (T X : Op ι) (V : Action F ι)

/-- A feasible common action minimizes effort at each fixed input (eq:split). -/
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

/-- Choose a minimizing common action (eq:split). -/
def best := Classical.choose (minimizer S X)

/-- Least effort against a common action (eq:split). -/
def least := effort S X (best S X)

/-- The chosen minimizer is feasible (eq:split). -/
lemma best_valid : Valid (best S X) := (minimizer S X).choose_spec.1

/-- Least effort is bounded by every feasible effort (eq:split). -/
lemma least_le (v : Valid V) : least S X ≤ effort S X V := (minimizer S X).choose_spec.2 V v
variable (P : Projectors F ι)

/-- Mean least effort for the whole pinching (eq:split). -/
def whole := readings S fun P => least S (pinch P X)

/-- Mean sum of least efforts for the separate blocks (eq:split). -/
def pieces := readings S fun P => ∑ i, least S (part P X i)

/-- Mean squared trace mass of outcomes summed over letters (eq:split). -/
def collision := readings S fun P => ∑ i, tr (P.E i*X)^2

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:split and costwhole.tex. The separate and
whole tests have identical mass and penalty terms. -/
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

/-- Mean trace reward after pinching (eq:split). -/
def after (S : Scan F ι) (T X : Op ι) := readings S fun P =>
  tr ((1-T)*(pinch P X*pinch P X))

namespace Choice
include k

/-- Test the optimizer with an individual positive input (eq:split). -/
lemma point (Y : Op ι) (p : 0 ≤ Y) :
    tr ((1-T)*(Y*Y)) - lam*least S Y ≤ u₀*(tr Y)^2 := by
  have e := k.test p (best_valid S Y)
  rwa [payoff,p.posSemidef.isHermitian.eq] at e

/-- Apply the homogeneous comparison separately to the outcome blocks (eq:split). -/
lemma individual (P : Projectors F ι) :
    tr ((1-T)*(pinch P B * pinch P B)) - lam*(∑ i, least S (part P B i)) ≤
    u₀ * ∑ i, tr (P.E i*B)^2 := by
  have e := sum_le_sum (s := univ) fun i _ => k.point _ (part_pos B P k.pos i)
  simp only [sum_sub_distrib,← Finset.mul_sum,← tr_sum,part_sum,part_mass] at e
  exact e

/-- Apply the comparison once to the entire pinching (eq:split). -/
lemma joint (P : Projectors F ι) (g : 0 < u₀) :
    tr ((1-T)*(pinch P B * pinch P B)) - lam*least S (pinch P B) ≤ u₀ := by
  simpa only [pinch_total,k.normalized g,one_pow,mul_one] using k.point _ (pinch_pos P k.pos)

/-- Obtain both averaged tests with the same pinched reward (eq:split). -/
theorem tests (g : 0 < u₀) :
    after S T B - lam*pieces S B ≤ u₀*collision S B ∧
      after S T B - lam*whole S B ≤ u₀ := by
  have f := readings_mono S (fun P => k.individual P)
  have e := readings_mono S (fun P => k.joint P g)
  simpa only [after,pieces,collision,whole,readings,Draw.sub,Draw.scale,Draw.const]
    using And.intro f e

end Choice
end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costrest.tex. Pointwise retained penalty and its expectation.
The loss in the trace-square is exactly the pinching energy. -/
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
variable {T : Op ι} (a : 0 ≤ T) (X : Op ι)

/-- Move the mean pinching inside a trace pairing (sec:inspect). -/
lemma pinched_mean (T : Op ι) :
    readings S (fun P => tr (T * pinch P X)) = tr (T * D S X) := by
  simp only [readings,D,← m_left,mixed_trace]

/-- Keep the saved shortfall in the estimate for reward lost under pinching (sec:inspect). -/
lemma loss_after (b : 0 ≤ X) :
    tr ((1-T)*(X*X)) - after S T X ≤
      (1-ScalePrice.Grove.Bill.keep)*energy S X - energyPair S T (X*X) + saved S a (X*X) := by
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

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

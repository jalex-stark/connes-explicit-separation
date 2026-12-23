import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costflow.tex eq:stopflow for the first-game payment. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
variable [Nonempty F] (S : Scan F ι)
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
variable {P : Op ι} {η : ℝ}

include k in
/-- The raw local inequality gives nonnegative insertion rate (eq:stopflow). -/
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
/-- A positive insertion strictly improves the raw perturbed objective (eq:stopflow). -/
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

/-- A maximizer of the raw objective must satisfy the stopping condition (eq:stopflow). -/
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

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costreuse.tex. Cash reserve at insertion weight 1.65. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
variable {x y r : ℝ}

/-- Clipped gain after the higher raw deficit price (sec:reuse). -/
def billCash (s : ℝ) := clipped s-billFee*deficit s

/-- The raw deficit price is positive (sec:reuse). -/
lemma billFee_pos : 0 < billFee := by norm_num [billFee,big,θ]

/-- Bound the adjusted gain below by the corrected middle branch (sec:reuse). -/
lemma billCash_low (h : x ≤ 1) : Penalty.mid (1-x)-billFee*deficit x ≤ billCash x := by
  rw [billCash,clipped,cubic_of_le h]
  gcongr
  exact le_max_left _ _

/-- The adjusted raw gain is nonnegative (sec:reuse). -/
lemma billCash_pos (h : 0 ≤ x) : 0 ≤ billCash x := by
  rcases le_total ScalePrice.Grove.Bill.keep x with g|g
  · simp only [billCash,deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact le_max_right _ _
  have a : 1-ScalePrice.Grove.Bill.keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-ScalePrice.Grove.Bill.keep := by norm_num [ScalePrice.Grove.Bill.keep]
  have e : 0 ≤ ScalePrice.Grove.Bill.keep-x := by linarith
  have m : Penalty.mid (1-ScalePrice.Grove.Bill.keep) ≤ Penalty.mid (1-x) := by
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  apply le_trans _ (billCash_low (show x ≤ 1 by linarith))
  rw [sub_nonneg,deficit,shortfall,max_eq_left e]
  refine le_trans ?_ ((show billFee*ScalePrice.Grove.Bill.keep^2 ≤ Penalty.mid (1-ScalePrice.Grove.Bill.keep) by
    norm_num [billFee,big,θ,ScalePrice.Grove.Bill.keep,Penalty.mid,Penalty.baseFee,z]).trans m)
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) billFee_pos.le

/-- Evaluate a lower bound for the raw gain at zero (sec:reuse). -/
lemma billCash_zero : billHigh 1 ≤ billCash 0 := by
  have e := billCash_low (x := 0) (by norm_num)
  simpa [deficit,shortfall,billHigh,max_eq_left (by norm_num [ScalePrice.Grove.Bill.keep] : 0 ≤ ScalePrice.Grove.Bill.keep)] using e

/-- Pay for the middle branch with the raw return allowance (sec:reuse). -/
lemma billReturn_pos (h : 0 ≤ x) :
    Penalty.mid x ≤ spend*x^3+decay*billCash 0 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le))
  norm_num [Penalty.mid,billHigh,billFee,big,θ,z,Penalty.baseFee,ScalePrice.Grove.Bill.keep,spend,decay,stretch]
  linarith only [h,sq_nonneg (x-173/1000),mul_nonneg h (sq_nonneg (x-173/1000))]

/-- Cover the excess branch near one with the raw return allowance (sec:reuse). -/
lemma billReturn_neg (h : 0 ≤ x) : negSide x ≤ decay*billCash 0 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left billCash_zero decay_pos.le)
  norm_num [negSide,lam,billHigh,Penalty.mid,billFee,big,θ,z,Penalty.baseFee,ScalePrice.Grove.Bill.keep,decay,stretch]
  linarith only [h,sq_nonneg (x-317/1000),mul_nonneg h (sq_nonneg (x-317/1000))]

/-- Compare the transition interval with the upper raw branch (sec:reuse). -/
lemma billTurn_low (a : 0 ≤ turnAt x) (b : turnAt x ≤ ScalePrice.Grove.Bill.keep) :
    negSide (x-1) ≤ decay * billHigh (1-turnAt x) := by
  norm_num [turnAt,stretch,β,ScalePrice.Grove.Bill.keep] at a b
  have l : 0 ≤ x-148/100 := by linarith only [a]
  have r : 0 ≤ 152/100-x := by linarith only [b]
  norm_num [negSide,billHigh,Penalty.mid,billFee,turnAt,lam,z,Penalty.baseFee,big,
    θ,decay,stretch,β,ScalePrice.Grove.Bill.keep]
  linarith only [r,mul_nonneg r l,pow_nonneg r 3]

/-- Use the adjusted gain at the second penalty throughout the transition (sec:reuse). -/
lemma billTurn_cash (a : 0 ≤ turnAt x) (h : x ≤ 165/100) :
    negSide (x-1) ≤ decay * billCash (turnAt x) := by
  have e : turnAt x ≤ 1 := by norm_num [turnAt,stretch,β]; linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (billCash_low e) decay_pos.le)
  rcases le_total (turnAt x) ScalePrice.Grove.Bill.keep with g|g
  · refine (billTurn_low a g).trans_eq ?_
    rw [deficit,shortfall,max_eq_left (sub_nonneg.mpr g),billHigh]
    ring
  · rw [deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact turn_high h

/-- Verify the adjusted return inequality on the left (sec:reuse). -/
lemma billReturn_left (a : x ≤ 1) :
    Flow.cubic x ≤ spend*Flow.first x^3+decay*billCash (Flow.second x) := by
  have e := sub_nonneg.mpr a
  rw [second_zero a,cubic_of_le a,Flow.first,max_eq_left e]
  exact billReturn_pos e

/-- Verify the adjusted return inequality on the right (sec:reuse). -/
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

/-- Obtain the raw return comparison for the clipped cubic (sec:reuse). -/
theorem billReturn_scalar (x : ℝ) :
    clipped x ≤ spend*Flow.first x^3+decay*billCash (Flow.second x) := by
  have p := mul_nonneg spend_pos.le (pow_nonneg (Flow.first_pos x) 3)
  refine max_le ?_ (add_nonneg p (mul_nonneg decay_pos.le (billCash_pos (Flow.second_pos x))))
  rcases le_total x 1 with h|h
  · exact billReturn_left h
  · exact (billReturn_right h).trans (le_add_of_nonneg_left p)

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costreuse.tex. Use the higher energy price in the Flow.second penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator

section
open BridgeLift Block
variable {X : Op ι} (a : 0 ≤ X)

include a in
/-- Express the corrected raw trace gain using the squared shortfall (sec:reuse). -/
lemma billCash_eq : spectral billCash X =
    spectral clipped X - billFee*spectral deficit X := by
  have e : billCash = clipped - billFee • deficit := rfl
  rw [spectral_eq a,spectral_eq a,spectral_eq a,e,map_sub,map_smul,tr_sub,tr_smul]

/-- Lift the scalar return comparison to the adjusted spectral trace (sec:reuse). -/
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
variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "Second" => (fc a Flow.second)

/-- Pay for a stopped penalty using the raw energy price (sec:reuse). -/
lemma billStop_price (h : Covers S P) (k : Stopped S T) (b : 0 ≤ Y) :
    θ*spend*tr ((1-T)*(Y*Y)) ≤ θ*billCE*energy S Y + tr (P*(Y*Y))/2 := by
  refine (Flow.stop_price Flow.ordinaryRate S h k b).trans ?_
  have d : Flow.energyRate Flow.ordinaryRate ≤ billCE := by norm_num [Flow.energyRate,Flow.ordinaryRate,billCE,mult,big,θ,z,lam]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d
    θ_pos.le) (energy_nn S b.posSemidef.isHermitian.eq)) le_rfl

include a in
/-- Compare corrected gain after costs to the raw potential (sec:reuse). -/
lemma billCash_paid (P : Op ι) :
    θ*spectral billCash T - cost P T/2 - θ*billCE*energy S T ≤ billPotential S P T := by
  rw [billCash_eq a,billPotential]
  have e : θ*billFee = big/2 := by norm_num [billFee,big,θ]
  rw [mul_sub,← mul_assoc θ billFee,e]
  linarith only [mul_le_mul_of_nonneg_left (correction_le S a)
    (div_nonneg (by norm_num [big] : 0 ≤ big) (by norm_num : (0:ℝ)≤2))]

/-- Transfer the stopped potential to the discounted second penalty (sec:reuse). -/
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

/-- The adjusted raw potential is nonpositive on its domain (sec:reuse). -/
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
/-- Derive the raw trace gain bound using the adjusted energy coefficient (sec:reuse). -/
theorem billBase_bound (h : Covers S P) (j : billSufficient S P) (d : T ≤ β • (1:Op ι)) :
    θ*spectral billCash T ≤ cost P T/2 + θ*billCE*energy S T := by
  linarith only [billCash_paid S a P,billNonpositive S h j (in_domain a d)]

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costgrove.tex eq:largeractive. Spectral gate for degree 459. -/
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
open Real

/-- Per full answer, the report is either identical or matches on a fraction at most err of the
parameters (eq:largeractive). -/
structure Gate (A B ι : Type) [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] where
  p : Draw A
  Q : Projectors B ι
  hit : A → B → Bool
  few : ∀ b, Grove.rate p (fun a => hit a b) ≤ err ∨ Grove.rate p (fun a => hit a b) = 1

namespace Gate
variable (d : Gate A B ι)

/-- Probability of matching a given raw answer (eq:largeractive). -/
def prob (b : B) := Grove.rate d.p (fun a => d.hit a b)

/-- Projector onto raw answers matching the parameter test (eq:largeractive). -/
def test (a : A) := BridgeWalsh.select d.Q (d.hit a)

/-- Mean raw match operator (eq:largeractive). -/
def M := mix d.p.w d.test

/-- Complementary mismatch operator (eq:largeractive). -/
def J := 1-d.M

/-- Raw mismatch form on a vector (eq:largeractive). -/
def bad (u : ι → ℂ) := ip u (d.J *ᵥ u)

/-- A raw parameter test is an orthogonal projector (eq:largeractive). -/
lemma orth (a : A) : Orth (d.test a) :=
  ⟨select_star d.Q (d.hit a),select_proj d.Q (d.hit a)⟩

/-- The raw mean match is positive (eq:largeractive). -/
lemma M_pos : 0 ≤ d.M := mix_nn d.p.pos _ fun a => proj_pos (d.orth a)

/-- The raw mean match is at most the identity (eq:largeractive). -/
lemma M_le : d.M ≤ 1 := mix_le d.p.pos d.p.total _ fun a => proj_le (d.orth a)

/-- The raw mismatch operator is positive (eq:largeractive). -/
lemma J_pos : 0 ≤ d.J := sub_nonneg.mpr d.M_le

/-- The raw mismatch operator is at most the identity (eq:largeractive). -/
lemma J_le : d.J ≤ 1 := sub_le_self _ d.M_pos

/-- Raw mismatch cost is nonnegative (eq:largeractive). -/
lemma bad_nn (u : ι → ℂ) : 0 ≤ d.bad u := ip_pos d.J_pos _

/-- Raw mismatch is bounded by the vector's squared norm (eq:largeractive). -/
lemma bad_le (u : ι → ℂ) : d.bad u ≤ N₂ u :=
  (to_forms d.J_le u).trans_eq (by rw [one_mulVec,ip_self])

/-- The mean match acts by the answer's hit probability on each block (eq:largeractive). -/
lemma apply_Q (b : B) : d.M*d.Q.E b = d.prob b • d.Q.E b := by
  rw [M,← m_right,prob,Grove.rate,← m_point]
  refine m_cong _ fun a => ?_
  rw [test,select_apply]
  split <;> simp

/-- The left block action has the same scalar (eq:largeractive). -/
lemma Q_M (b : B) : d.Q.E b*d.M = d.prob b • d.Q.E b := by
  have e := congrArg Matrix.conjTranspose (d.apply_Q b)
  simpa only [conjTranspose_mul,(d.Q.pos b).posSemidef.isHermitian.eq,
    d.M_pos.posSemidef.isHermitian.eq,conjTranspose_smul,star_trivial] using e

/-- The hit probability is nonnegative (eq:largeractive). -/
lemma prob_nn (b : B) : 0 ≤ d.prob b := by
  unfold prob Grove.rate
  exact d.p.nn fun a => by split <;> simp

/-- The hit probability is at most one (eq:largeractive). -/
lemma prob_le (b : B) : d.prob b ≤ 1 := by
  rw [prob,Grove.rate]
  exact (d.p.mono (g:=fun _ => (1:ℝ)) fun a => by split <;> simp).trans_eq (d.p.const _)

/-- Resolve raw mismatch into the individual answer contributions (eq:largeractive). -/
lemma bad_eq (u : ι → ℂ) :
    d.bad u = ∑ b, (1-d.prob b)*N₂ (d.Q.E b *ᵥ u) := by
  have e : d.J = ∑ b, (1-d.prob b) • d.Q.E b := by
    conv_lhs => rw [← Matrix.mul_one d.J,← d.Q.sum,Matrix.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [J,Matrix.sub_mul,Matrix.one_mul,apply_Q,sub_smul,one_smul]
  simp only [bad,e,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r,Leakage.energy u (HS.orth _ _)]
variable (u : ι → ℂ)

/-- Compute an answer component of the mean matched vector (eq:largeractive). -/
lemma on_mean (b : B) :
    d.Q.E b *ᵥ (d.M *ᵥ u) = d.prob b • (d.Q.E b *ᵥ u) := by
  rw [mulVec_mulVec,Q_M,smul_mulVec]

/-- Applying the mean match reduces mismatch by the squared raw cutoff (eq:largeractive). -/
lemma missed_mean : d.bad (d.M *ᵥ u) ≤ err^2*d.bad u := by
  simp only [bad_eq,on_mean,sq_scale,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rcases (show d.prob b ≤ err ∨ d.prob b = 1 from d.few b) with e|e
  · rw [← mul_assoc,← mul_assoc,mul_comm (err^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.prob_nn b) e 2)
        (sub_nonneg.mpr (d.prob_le b))) (sq_nonnegative _)
  · simp [e]

/-- Compute the accepted mass from the individual answer probabilities (eq:largeractive). -/
lemma accepted :
    ip u (d.M *ᵥ u) = ∑ b, d.prob b*N₂ (d.Q.E b *ᵥ u) := by
  have e := d.bad_eq u
  rw [bad,J,sub_mulVec,one_mulVec,ip_sub_r,ip_self] at e
  simp only [sub_mul,one_mul,sum_sub_distrib,Leakage.resolve] at e
  linarith only [e]

/-- Result of the raw parameter test on the input vector (eq:largeractive). -/
def sampled (a : A) := d.test a *ᵥ u

/-- Averaging the sampled vectors applies the mean match (eq:largeractive). -/
lemma expected : d.p.mean (d.sampled u) = d.M *ᵥ u := (apply_mix ..).symm

/-- The within-line variance costs at most the raw cutoff times mismatch (eq:largeractive). -/
lemma sampled_var : var d.p (d.sampled u) ≤ err*d.bad u := by
  have e : d.p.E (fun a => N₂ (d.sampled u a)) = ip u (d.M *ᵥ u) := by
    simp only [M,m_ip,sampled,Leakage.energy u (d.orth _)]
  rw [var,e,expected,accepted,← Leakage.resolve d.Q (d.M *ᵥ u),bad_eq]
  simp only [on_mean,sq_scale,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← sub_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonnegative _)
  rcases (show d.prob b ≤ err ∨ d.prob b = 1 from d.few b) with k|k
  · nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (d.prob_le b))]
  · simp [k]
variable (v : ι → ℂ)

/-- The root mismatch is subadditive (eq:largeractive). -/
lemma bad_add :
    √(d.bad (u+v)) ≤ √(d.bad u) + √(d.bad v) := by
  have g (w : ι → ℂ) : d.bad w = N₂ (root d.J_pos *ᵥ w) := by
    rw [sq_gram,Bridge.gram,root_star,root_sq]; rfl
  rw [g,g,g,mulVec_add]
  exact sqrt_le_iff.mpr ⟨by positivity,Stack.vector_add _ _⟩

/-- Moving a vector changes root mismatch by at most its displacement (eq:largeractive). -/
lemma bad_move :
    √(d.bad u) ≤ √(d.bad v) + √(N₂ (u-v)) := by
  have k := d.bad_add v (u-v)
  rw [add_sub_cancel] at k
  exact k.trans (add_le_add le_rfl (sqrt_le_sqrt (d.bad_le _)))

end Gate
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costgrove.tex. Compare the between-line variation to deviation from point data. -/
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
open Real Decoder

omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)
variable (f : Point F → ι → ℂ) (Y : L → T → ι → ℂ)

/-- Mean squared distance from a point function to the sampled line array (sec:grove). -/
def distance := (Lns).E (fun w => (Par).E (fun t => N₂ (f (s.atPt w t)-Y w t)))

/-- Mean parameter variance within a line (sec:grove). -/
def linePart := (Lns).E (fun w => var (Par) (Y w))

/-- The array distance is nonnegative (sec:grove). -/
lemma dist_nn : 0 ≤ distance s f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- Control the variation of point averages using a nearby line array (sec:grove). -/
lemma point_motion :
    √(var (Lns) (s.along f)) ≤ ratio*(√(distance s f Y)+√(linePart Y)) := by
  refine (s.centered f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (s.atPt w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

end Slots
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costgrove.tex. Mismatch and variance of all parameterized line gates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Lns" => (Draw.uniform L)

/-- Raw parameter tests with the same uniform parameter law on every line (sec:grove). -/
structure Cloud (L T B ι : Type) [Fintype L] [Fintype T] [Nonempty T]
    [Fintype B] [Fintype ι] [DecidableEq ι] where
  gate : L → Gate T B ι
  uniform : ∀ w, (gate w).p = (Draw.uniform T)

namespace Cloud
variable (d : Cloud L T B ι) (u v : ι → ℂ)

/-- Sampled response at each line and parameter (sec:grove). -/
def response (w : L) := (d.gate w).sampled u

/-- Average raw mismatch over the lines (sec:grove). -/
def cost := (Lns).E fun w => (d.gate w).bad u

/-- Pay for internal variance using the raw match cutoff (sec:grove). -/
lemma inside : Slots.linePart (d.response u) ≤ err*d.cost u := by
  rw [cost,← Draw.scale,Slots.linePart]
  refine Draw.mono _ fun w => ?_
  rw [← d.uniform w]
  exact (d.gate w).sampled_var _

end Cloud
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! costgrove.tex. A decoded label agrees everywhere with one report on each line. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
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
namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Par" => (Draw.uniform T)
variable (v : ι × κ → ℂ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [DecidableEq F] {s : Slots e L T} {f : A → Point F → F}
namespace Review
variable {N : Instruments F κ} (d : Review s N f B) (a : A)

/-- Build the raw parameter tests from the physical measurement (sec:grove). -/
def rawScreen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Review s N f B)
    (a : A) : Cloud L T B (ι × κ) where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (d.Q w)
    hit t b := decide (d.read w t b = f a (s.atPt w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- Identify each parameter test with the corresponding lifted scalar effect (sec:grove). -/
lemma rawSingle (w : L) (t : T) :
    ((d.rawScreen ι a).gate w).test t =
      (BR).op (((scan e N).P (s.atPt w t) (s.prompt w t)).E (f a (s.atPt w t))) := by
  rw [d.observed]
  simp only [rawScreen,Gate.test,BridgeWalsh.select,Actor.pvm,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

end Review
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
end

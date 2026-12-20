import Connes.GapFormal.RawStop
import Connes.GapFormal.RawCubic

/-! costreuse.tex. Use the higher energy price in the Flow.second penalty. -/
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

#print axioms billReward_return

end

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "First" => (fc a Flow.first)
local notation "Second" => (fc a Flow.second)
/-- Pay for a stopped penalty using the raw energy price (sec:reuse). -/
lemma billStop_price (h : Covers S P) (k : Stopped S T) (b : 0 ≤ Y) :
    θ*spend*tr ((1-T)*(Y*Y)) ≤ θ*billCE*energy S Y + tr (P*(Y*Y))/2 := by
  refine (Flow.stop_price S h k b).trans ?_
  have d : ce ≤ billCE := by norm_num [ce,billCE,mult,big,θ,z,lam]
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

#print axioms billStop_price
#print axioms billTransfer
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

#print axioms billNonpositive
#print axioms billBase_bound

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

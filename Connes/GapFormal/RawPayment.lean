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
    (j : Sufficient rawRate S (Ramp.priceOp S K)) : Static S K := by
  intro X a b
  have e := base_bound S (Flow.initial_pos b) p j (initial_upper a)
  rw [show gainAt rawRate = billCash from rfl,cost_initial,energy_initial] at e
  have d := energy_nn S a.posSemidef.isHermitian.eq
  have c := positive_pair (covers_pos S p) (show 0 ≤ X^2 by
    rw [pow_two]
    exact square_pos a.posSemidef.isHermitian.eq)
  have h := keep_reward a b
  rw [Ramp.digest]
  norm_num [θ,energyRate,rawRate,β,ce,z,big,mult,lam] at e ⊢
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
theorem sufficient (s : ScoreBound m) (w : Funded S) : Sufficient rawRate S P₂ := by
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
  simp only [Flow.slack,rawRate]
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

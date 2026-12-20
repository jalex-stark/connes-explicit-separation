import Connes.GapFormal.RawPay

/-! costcairn.tex. Reserve 92 percent of the integrated reward for raw lines. -/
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


variable [Nonempty F] (S : Scan F ι)

/-- The higher deficit price preserves at least 99 percent of the corrected gain (sec:cairn). -/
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

/-- Retain 99 percent of the reward at the initial penalty (sec:cairn). -/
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

/-- costrest.tex, with the raw-line margin in the reward (sec:cairn). -/
def Static (K : Op ι) : Prop :=
  ∀ (X : Op ι) (h : 0 ≤ X), X ≤ 1 →
    92/100*Ramp.reward h ≤ Ramp.digest S (Ramp.priceOp S K) X

/-- Allow for the energy price change and retain 92 percent in the static estimate (sec:cairn). -/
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

#print axioms keep_reward
#print axioms fixed
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.RawFunding

/-! costwhole.tex. Combine tests at the first-game rates. -/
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


variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))
local notation "K₁" => ((3/2 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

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

#print axioms sufficient
#print axioms static_from_tests
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

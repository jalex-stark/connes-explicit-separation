import Connes.GapFormal.RawJoint

/-! costscaleprice.tex. Integrate the first-game comparison along the same ramp. -/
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


open Real Ramp BridgeLift Block
variable [Field F] (S : Scan F ι) {X : Op ι} (h : 0 ≤ X)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

open Penalty

/-- Integrate the reduced reward on a common exact rule (sec:scaleprice). -/
theorem averaged {K : Op ι} (s : Raw.Static S K) :
    ∃ Q : Grid, Fits Q (Ramp.spectra S h) ∧
      92/100*Q.avg (fun u => Ramp.score (Ramp.total S h u)) ≤
      Q.avg (fun u => digest S (priceOp S K) (Ramp.total S h u)) := by
  obtain ⟨Z,k⟩ := path_total S h
  let φ := fun u => Ramp.score (Ramp.total S h u) - 100/92*digest S (priceOp S K) (Ramp.total S h u)
  have c : Continuous (fun u => volumeWeight u * φ u) := by
    simp_rw [φ,mul_sub,mul_left_comm (volumeWeight _) (100/92)]
    exact (path_score k).sub (continuous_const.mul (path_digest S k _))
  have e := integrate k φ c fun u a => by
    unfold φ
    linarith only [s _ (k.pos u) (k.le u a.1.le)]
  obtain ⟨Q,m,j⟩ := exact_grid (Ramp.spectra S h) φ (fun i => eig_nonneg _ _) c
  have g := j.le.trans e
  unfold φ at g
  rw [Grid.sub,Grid.mul] at g
  exact ⟨Q,m,by linarith only [g]⟩

/-- Linear trace inequality at first-game rates, keeping the original charge operator
(sec:scaleprice). -/
def Paid (r v e k : ℝ) : Prop :=
  92/100*gain*(r-e) ≤ (3/2)*(coeff/θ)*k + 22*(2*v) + 16/10*e

/-- Derive the raw linear trace inequality including the scaled charge (sec:scaleprice). -/
theorem integrated {K : Op ι} (p : 0 ≤ K) (s : Raw.Static S ((3/2:ℝ) • K))
    (j : JointPrice S) (a : 0 ≤ X) :
    Paid (tr (X^2)) (tr (C₁ * X^2)) (energy S X) (tr (K*tau S (X^2))) := by
  obtain ⟨Q,b,d⟩ := averaged S a s
  unfold digest at d
  rw [score_total S a b,Grid.add,Grid.mul,Grid.mul] at d
  have v : 0 ≤ cv*β^2*Q.avg (Ramp.spread S a) := by
    refine mul_nonneg (mul_nonneg cv_pos.le (sq_nonneg _)) (Grid.nonneg _ ?_)
    intro u
    rw [split_spread]
    exact add_nonneg (Block.within_nn S a u) (Block.between_nn S a u)
  have c := Ramp.charge S a b (smul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) p)
  rw [Matrix.smul_mul,tr_smul] at c
  have r := linear_price (sqrt_nonneg (2*tr (C₁*X^2))) (sqrt_nonneg (energy S X))
  rw [sq_sqrt (mul_nonneg (by norm_num) (Ramp.var_pos S a)),sq_sqrt (Ramp.en_pos S a)] at r
  unfold Paid
  linarith only [d,j a Q b,c,v,r]

#print axioms averaged
#print axioms integrated
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice

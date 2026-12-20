import Connes.GapFormal.DiscountHead

/-! Dinur/paper/costbatch.tex, fluctuation input. For the fixed
parameters R₁ equals q₁. Prove the bound directly in operator order. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

open Fee
variable (j : ℕ)
local notation "C₁" => (Channel.variance (primary S))
local notation "C₂" => (Channel.variance (primary R))

open Bill

/-- The remaining signed operator after the two batch deductions (sec:ramp). -/
def remainderOp := a₁ • C₁ + b₁ • L S C₁ + G₀ • m.good

/-- The complement of primary variance is positive (sec:ramp). -/
lemma variance_capacity : 0 ≤ 1-C₁ := by
  rw [← L_one]
  exact L_pos S 1 zero_le_one

/-- Bound the geometric remainder by the initial variance price (sec:ramp). -/
theorem fluct_cap : geo S (remainderOp m) ≤ q₁ • (1:Op ι) := by
  have b : b₁ • L S C₁ ≤ 0 := by
    rw [← neg_nonneg,← neg_smul]
    exact smul_nonneg (neg_nonneg.mpr b_neg.le) (L_pos _ _ (Player.primary_pos _))
  have g : G₀ • m.good ≤ q₁ • (1-C₁) :=
    (smul_le_smul_of_nonneg_left m.good_cap g_pos.le).trans
      (smul_le_smul_of_nonneg_right g_le (variance_capacity (S:=S)))
  have a : remainderOp m ≤ a₁ • C₁ + q₁ • (1-C₁) :=
    add_le_add (add_le_of_nonpos_right b) g
  rw [← resol_step S (geo S _),← resol_step S (q₁ • (1:Op ι))]
  apply resol_mono
  rw [step_geo,map_smul,step_eq,L_one]
  refine (smul_le_smul_of_nonneg_left a w_pos.le).trans_eq ?_
  unfold q₁ w
  module

variable {X : Op ι}

/-- Mass lost in replacing line pinching by the mean channel equals the variance trace
(sec:ramp). -/
lemma fluct_mass :
    tr (D S X - L S X) = tr (C₁*X) := by
  have a := D_trace S 1 X
  have b := L_trace S 1 X
  rw [D_one,Matrix.one_mul,Matrix.one_mul] at a
  rw [L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub,Matrix.one_mul] at b
  rw [tr_sub]
  linarith only [a,b]

/-- Separate the mean channel input and pay for the remaining fluctuation (sec:ramp). -/
theorem fluctuate (h : 0 ≤ X) :
    tr (remainderOp m*geo S (D S X)) ≤
    tr (L S (geo S (remainderOp m))*X) + q₁*tr (C₁*X) := by
  have g := bound_left (fluct_cap m) (sub_nonneg.mpr (compare_channels S _ h))
  rw [Matrix.smul_mul,Matrix.one_mul,tr_smul,fluct_mass,Matrix.mul_sub,tr_sub] at g
  rw [← geo_trace,L_trace]
  linarith only [g]

#print axioms fluct_cap
#print axioms fluctuate
end Grove
end MIPStar.GapFormal.ScalePrice

import Connes.GapFormal.FlowReserve

/-! costreuse.tex, returning from a stopped penalty to the second penalty. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {P T Y : Op ι} (a : 0 ≤ T)
local notation "First" => (fc a first)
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

#print axioms stop_price
#print axioms transfer
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

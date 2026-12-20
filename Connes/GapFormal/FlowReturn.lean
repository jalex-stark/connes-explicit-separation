import Connes.GapFormal.FlowScatter

/-! costreuse.tex eq:returnscalar with costrest.tex parameters.
Use the same truncated gain at the second penalty. -/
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


/-- Expansion factor for the second penalty (eq:returnscalar). -/
def stretch : ℝ := 404/100
/-- Inverse squared expansion used to weight the return (eq:returnscalar). -/
def decay := 1/stretch^2
/-- Fraction of the cubic term charged immediately (eq:returnscalar). -/
def spend : ℝ := 77/100
/-- Positive deficit below one (eq:returnscalar). -/
def first (s : ℝ) := max (1-s) 0
/-- Second penalty formed by stretching the deficit below the affine slope (eq:returnscalar). -/
def second (s : ℝ) := max (β-stretch*max (β-s) 0) 0
/-- Clipped gain after subtracting the retained deficit price (eq:returnscalar). -/
def cash (s : ℝ) := clipped s-Penalty.fee*deficit s

/-- The expansion factor is positive (eq:returnscalar). -/
lemma stretch_pos : 0 < stretch := by norm_num [stretch]
/-- The return weight is positive (eq:returnscalar). -/
lemma decay_pos : 0 < decay := by norm_num [decay,stretch]
/-- The return weight is strictly less than one (eq:returnscalar). -/
lemma decay_lt : decay < 1 := by norm_num [decay,stretch]
/-- The immediate cubic coefficient is positive (eq:returnscalar). -/
lemma spend_pos : 0 < spend := by norm_num [spend]
/-- The retained deficit price is positive (eq:returnscalar). -/
lemma fee_pos : 0 < Penalty.fee := by norm_num [Penalty.fee,mult,θ]
/-- The correction multiplier is positive (eq:returnscalar). -/
lemma mult_pos : 0 < mult := by norm_num [mult]

/-- The first penalty is nonnegative (eq:returnscalar). -/
lemma first_pos (x : ℝ) : 0 ≤ first x := le_max_right _ _
/-- The second penalty is nonnegative (eq:returnscalar). -/
lemma second_pos (x : ℝ) : 0 ≤ second x := le_max_right _ _
/-- The second penalty is bounded by the affine slope (eq:returnscalar). -/
lemma second_le (x : ℝ) : second x ≤ β :=
  max_le (sub_le_self _ (mul_nonneg stretch_pos.le (le_max_right _ _))) (by norm_num [β])

/-- Below one the cubic is the middle branch in the deficit coordinate (eq:returnscalar). -/
lemma cubic_of_le (h : x ≤ 1) : cubic x = Penalty.mid (1-x) := by
  rw [cubic,excess,max_eq_right (sub_nonpos.mpr h),Penalty.mid]
  ring

/-- The unclipped corrected middle branch bounds the gain from below (eq:returnscalar). -/
lemma cash_low (h : x ≤ 1) : Penalty.mid (1-x)-Penalty.fee*deficit x ≤ cash x := by
  rw [cash,clipped,cubic_of_le h]
  gcongr
  exact le_max_left _ _

/-- The corrected clipped gain is nonnegative (eq:returnscalar). -/
lemma cash_pos (h : 0 ≤ x) : 0 ≤ cash x := by
  rcases le_total keep x with g|g
  · simp only [cash,deficit,shortfall,max_eq_right (sub_nonpos.mpr g)]
    norm_num
    exact le_max_right _ _
  have a : 1-keep ≤ 1-x := by linarith
  have b : 0 ≤ 1-keep := by norm_num [keep]
  have e : 0 ≤ keep-x := by linarith
  have m : Penalty.mid (1-keep) ≤ Penalty.mid (1-x) := by
    have z1 : 0 ≤ z := by norm_num [z]
    have z2 : 0 ≤ 1-z := by norm_num [z]
    unfold Penalty.mid
    gcongr
  apply le_trans _ (cash_low (show x ≤ 1 by linarith))
  rw [sub_nonneg,deficit,shortfall,max_eq_left e]
  refine le_trans ?_ ((show Penalty.fee*keep^2 ≤ Penalty.mid (1-keep) by
    norm_num [Penalty.fee,mult,θ,keep,Penalty.mid,baseFee,z]).trans m)
  exact mul_le_mul_of_nonneg_left (by gcongr; linarith) fee_pos.le

#print axioms cash_pos
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

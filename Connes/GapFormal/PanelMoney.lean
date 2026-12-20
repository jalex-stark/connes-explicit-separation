import Connes.GapFormal.PanelFare

/-! sec:packed. Combining the charges by weighted Cauchy. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Panel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)

/-- A contribution x paid from raw mass w with squared coefficient c (sec:packed). -/
structure Paid (x w c : ℝ) : Prop where
  hw : 0 ≤ w
  hc : 0 ≤ c
  limit : x ≤ √w * √c

namespace Paid
variable {x w c y u d : ℝ}

/-- Combine two weighted Cauchy bounds by addition (sec:packed). -/
lemma plus (a : Paid x w c) (b : Paid y u d) : Paid (x+y) (w+u) (c+d) := by
  refine ⟨add_nonneg a.hw b.hw,add_nonneg a.hc b.hc,?_⟩
  have h := Signal.sum_cs (T:=Bool) (f:=fun i => if i then w else u)
    (g:=fun i => if i then c else d) (h:=fun i => if i then x else y)
    (by rintro (_|_); exact b.hw; exact a.hw)
    (by rintro (_|_); exact b.hc; exact a.hc)
    (by rintro (_|_); exact b.limit; exact a.limit)
  simpa only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] using h

/-- Charge a single root term using a positive weight (sec:packed). -/
lemma single (hw : 0 < w) (hx : 0 ≤ x) {a b : ℝ} (h : a ≤ b) :
    Paid (a*√x) (w*x) (b^2/w) := by
  refine ⟨mul_nonneg hw.le hx,div_nonneg (sq_nonneg _) hw.le,?_⟩
  refine (mul_le_mul_of_nonneg_right (h.trans (le_abs_self b)) (sqrt_nonneg x)).trans ?_
  rw [← sqrt_mul (mul_nonneg hw.le hx),mul_comm w x,mul_assoc,
    mul_div_cancel₀ _ hw.ne',sqrt_mul hx,sqrt_sq_eq_abs,mul_comm]

/-- Close the weighted inequality by bounding the total coefficient (sec:packed). -/
lemma close (a : Paid x w c) {p t : ℝ} (h : √p ≤ x) (k : c ≤ t) : p ≤ w*t := by
  refine (sqrt_le_iff.mp (h.trans a.limit)).2.trans ?_
  rw [mul_pow,sq_sqrt a.hw,sq_sqrt a.hc]
  exact mul_le_mul_of_nonneg_left k a.hw

end Paid
#print axioms Paid.plus
#print axioms Paid.single
#print axioms Paid.close
end MIPStar.GapFormal.ScalePrice.Panel

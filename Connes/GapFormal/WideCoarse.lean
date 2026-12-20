import Connes.GapFormal.WideLaw

/-! costrank.tex. Correlation of point and raw line profiles. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

variable (q : Fintype.card F = 2^18)
include q

/-- Bound covariance of scalar raw point and line functions (sec:directions). -/
lemma mixed_cov (u : V F → ℝ) (g : Lines F → ℝ) :
    2*((Lns).E (fun w => (Par).E fun t => u (run w t)*g w) - (Pts).E u * (Lns).E g) ≤
      radius * (Moving.variance (Pts) u + Moving.variance (Lns) g) := by
  let f (w : Lines F) := (Par).E fun t => u (run w t)
  have j : (Lns).E f = (Pts).E u := points (F:=F) u
  have b : Moving.variance (Lns) f ≤ radius^2*Moving.variance (Pts) u := by
    rw [Moving.variance,j,show (Lns).E (fun w => (f w)^2) = _ from along_second q u,
      add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num [W.s₀]) rad_ok.2)
      (variance_pos _ _)
  have i : radius⁻¹*Moving.variance (Lns) f ≤ radius*Moving.variance (Pts) u := by
    rw [inv_mul_le_iff₀ rad_ok.1,← mul_assoc,← pow_two]
    exact b
  have k := Curve.young (Lns) g f rad_ok.1
  rw [j] at k
  have z := (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by norm_num : (0:ℝ) ≤ 2)).trans k
  simp only [Draw.scale']
  simp only [f,mul_comm (g _)] at z
  linarith only [z,i]

/-- Extend the raw incidence bound to vector profiles (sec:directions). -/
theorem coarse (u : V F → B → ℝ) (g : Lines F → B → ℝ) :
    2*((Lns).E (fun w => (Par).E fun t => Grove.Decode.inner (u (run w t)) (g w)) -
      Grove.Decode.inner (meanV (Pts) u) (meanV (Lns) g)) ≤
    radius * (fluct (Pts) u + fluct (Lns) g) := by
  have k := sum_le_sum (s:=univ) fun i _ =>
    mixed_cov q (fun x => u x i) (fun w => g w i)
  simp only [Moving.variance,← Finset.mul_sum,sum_sub_distrib,sum_add_distrib] at k
  simp only [Grove.Decode.inner,fluct,meanV,mass,Draw.sum]
  exact k

#print axioms coarse
end MIPStar.GapFormal.ScalePrice.Wide

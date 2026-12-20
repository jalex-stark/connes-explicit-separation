import Connes.GapFormal.WideModes

/-! costlines.tex. The adjoint incidence average also contracts centered variance. -/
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

variable (g : Lines F → ℝ)
/-- Average a line observable over raw lines through a point (sec:planes). -/
def across (x : V F) := (Dirs).E fun s => g (through x s)

/-- Averaging over points recovers the mean line observable (sec:planes). -/
lemma across_mean : (Pts).E (across g) = (Lns).E g := by
  have k := incident (F:=F) (fun _ w _ => g w)
  simpa only [Draw.const] using k

/-- Control the variance of the point averages by the raw incidence estimate (sec:planes). -/
lemma across_var (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across g) ≤ W.s₀*Moving.variance (Lns) g := by
  let f (w : Lines F) := (Par).E fun t => across g (run w t)
  have i : (Lns).E f = (Lns).E g := (points (F:=F) (across g)).trans (across_mean g)
  have j : (Lns).E (fun w => g w*f w) = (Pts).E (fun x => (across g x)^2) := by
    have k := incident (F:=F) (fun x w _ => g w*across g x)
    simp only [Draw.scale,Draw.scale'] at k
    exact k.symm.trans (Draw.cong _ fun _ => (sq _).symm)
  have v : Moving.variance (Lns) f = 1/262144 * Moving.variance (Pts) (across g) := by
    rw [Moving.variance,i,show (Lns).E (fun w => (f w)^2) = _ from
      along_second q (across g),across_mean,add_sub_cancel_left]
  have k := Curve.young (Lns) g f (by norm_num : (0:ℝ) < 1/262144)
  rw [j,i,← sq,v] at k
  have a := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans k
  have b : Moving.variance (Pts) (across g) =
      (Pts).E (fun x => (across g x)^2)-((Lns).E g)^2 := by rw [Moving.variance,across_mean]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num [W.s₀] : (1:ℝ)/262144 ≤ W.s₀) (variance_pos _ _))
  linarith only [a,b]

#print axioms across_var
end MIPStar.GapFormal.ScalePrice.Wide

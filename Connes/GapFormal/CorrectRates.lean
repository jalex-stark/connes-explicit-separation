import Connes.GapFormal.CorrectSelect

/-! costdirections.tex. Initial and subsequent numerical contraction rates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss


variable {e a b : ℝ}

/-- Verify the upper bound on error after the first correction (sec:directions). -/
lemma initial_rate (h : e ≤ 172/1000) (k : unit^2 ≤ b)
    (c : a*b ≤ 17*(e*(1-e))) : a ≤ 373/10000 := by
  by_contra! g
  have p : 0 ≤ a := by linarith only [g]
  have w := mul_le_mul_of_nonneg_left k p
  unfold unit at w
  linarith only [w,c,h,g,sq_nonneg (e-172/1000)]

/-- Verify the contraction factor for subsequent corrections (sec:directions). -/
lemma next_rate (h : 4456 ≤ b)
    (c : a*(b*(Plane.cutoff-1/10)^2) ≤ 17*(e*(1-e))) (p : 0 ≤ a) :
    a ≤ e/3 := by
  unfold Plane.cutoff at c
  linarith only [mul_le_mul_of_nonneg_left h p,c,sq_nonneg e,p]

variable (f : FunctionOn F) (S : Finset F)

/-- The expected remaining error is nonnegative (sec:directions). -/
lemma after_nn : 0 ≤ after f S := avg_nn S (fun _ => error_nn _ _)

/-- Make the initial correction while retaining a large set of directions (sec:directions). -/
theorem first_move [CharP F 2] (q : Fintype.card F = 2^18)
    (h : (Par).E (err f) < 172/1000) :
    ∃ (S : Finset F) (s : F), 13108 ≤ #S ∧ err f s ≤ Plane.cutoff ∧
      error (improve f s) S ≤ 373/10000 := by
  obtain ⟨T,t,l,p,w,i,k⟩ := select _ q (err_nn f) h
  have n : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨s,hs,e⟩ := choose_first f T n
  exact ⟨T,s,l,(w s hs).trans (sub_le_self _ p.le),e.trans
    (initial_rate i k (contract f T q n p.le w))⟩

#print axioms next_rate
#print axioms first_move
end MIPStar.GapFormal.ScalePrice.Correction

import Connes.GapFormal.CorrectReverse

/-! costdirections.tex. Choose nearest reports with fixed ties in each direction. -/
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


/-- Field-valued function on points (sec:directions). -/
abbrev FunctionOn (F : Type) := Point F → F

variable (f : FunctionOn F)

/-- Choose a nearest legal report on a given line with fixed ties (sec:directions). -/
def report (w : Line F) := closest (Par) readAt (f ∘ run w)
/-- Replace each value by its nearest line prediction at a given slope (sec:directions). -/
def improve (s : F) (x : Point F) := readAt (x 0) (report f (name x s))
/-- Pointwise mismatch introduced by the directional correction (sec:directions). -/
def lossAt (s : F) (x : Point F) := δ₀ (f x) (improve f s x)
/-- Mean cost of one directional correction (sec:directions). -/
def err (s : F) := (Pts).E (lossAt f s)

/-- Correction cost is nonnegative (sec:directions). -/
lemma err_nn (s : F) : 0 ≤ err f s := (Pts).nn fun _ => miss_nn _ _
/-- Correction cost is at most one (sec:directions). -/
lemma err_cap (s : F) : err f s ≤ 1 :=
  ((Pts).mono (fun x => miss_cap (f x) (improve f s x))).trans ((Pts).const 1).le

/-- Compute the variance of the Boolean correction error (sec:directions). -/
lemma err_var (s : F) : Moving.variance (Pts) (lossAt f s) = err f s*(1-err f s) := by
  have k (x : Point F) : (lossAt f s x)^2 = lossAt f s x := by
    unfold lossAt Grove.Decode.miss
    split <;> norm_num
  simp only [Moving.variance,k,err]
  ring

/-- Express a report's disagreement as one minus its agreement (sec:directions). -/
lemma word_err (w : Line F) (r : Word F) :
    (Par).E (fun t => δ₀ (f (run w t)) (readAt t r)) =
      1-agrees (Par) readAt (f ∘ run w) r := by
  unfold Grove.Decode.agrees
  conv_rhs => lhs; rw [← (Par).const 1]
  rw [← Draw.sub]
  refine (Par).cong fun t => ?_
  rw [miss_swap]
  simp only [Function.comp_apply,Grove.Decode.miss]
  split <;> norm_num

/-- The best report costs at most any bounded-degree candidate (sec:directions). -/
lemma nearest_line (w : Line F) (g : F → F) (h : Degree 14 g) :
    errLine f w ≤ (Par).E fun t => δ₀ (f (run w t)) (g t) := by
  obtain ⟨r,e⟩ := h.letters
  have i : g = fun t => readAt t r := funext fun t => (e t).symm
  rw [i,word_err]
  exact sub_le_sub_left (agrees_le (Par) readAt (f ∘ run w) r) _

#print axioms err_var
#print axioms nearest_line
end MIPStar.GapFormal.ScalePrice.Correction

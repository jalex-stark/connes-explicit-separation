import Connes.GapFormal.SlotPass

/-! costfirst.tex. Maximal correlation from the two conditional expectations. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

open Real
local notation "SharedLaw" => (U (Shared F))
local notation "Personal" => (U (Private F))
variable (f g : Prompt F → ℝ)
local notation "G₁" => (game r e c d)

/-- Compute the first question mean from the common seed (sec:intermediate). -/
lemma left_mean :
    avg G₁ (fun x _ => f x) = (SharedLaw).E (conditional d f) := by
  rw [draw,Wire.uniform_prod]
  simp only [Wire.uniform_prod (X:=Private F) (Y:=Private F),ask,take,
    Bool.false_eq_true,ite_false,Draw.const]
  rfl

/-- Compute the second question mean from the common seed (sec:intermediate). -/
lemma right_mean :
    avg G₁ (fun _ y => g y) = (SharedLaw).E (conditional d g) := by
  rw [draw,Wire.uniform_prod]
  simp only [Wire.uniform_prod (X:=Private F) (Y:=Private F),ask,take,
    ite_true,Draw.const]
  rfl

/-- Conditional independence factors the product given the common seed (sec:intermediate). -/
lemma both_mean :
    avg G₁ (fun x y => f x*g y) =
      (SharedLaw).E (fun s => conditional d f s*conditional d g s) := by
  rw [draw,Wire.uniform_prod]
  refine Draw.cong _ fun s => ?_
  rw [Wire.uniform_prod]
  simp only [ask,take,Bool.false_eq_true,ite_true,ite_false,Draw.scale,Draw.scale',
    conditional]

/-- The correlation parameter is bounded by the active pilot probability (sec:intermediate). -/
theorem correlation : Correlation G₁ (1-passRate) := by
  intro f g a b
  rw [left_mean] at a
  rw [right_mean] at b
  rw [both_mean,left_mean r e c d (fun x => (f x)^2),
    right_mean r e c d (fun y => (g y)^2)]
  have k := (scalar_cs (SharedLaw) (conditional d f) (conditional d g)).trans
    (mul_le_mul (sqrt_le_sqrt (contract d f a)) (sqrt_le_sqrt (contract d g b))
      (sqrt_nonneg _) (sqrt_nonneg _))
  have w : 0 ≤ 1-passRate := by norm_num [passRate]
  rw [sqrt_mul w,sqrt_mul w,mul_mul_mul_comm,mul_self_sqrt w,← mul_assoc] at k
  exact k

#print axioms correlation
end MIPStar.GapFormal.ScalePrice.First.Slot

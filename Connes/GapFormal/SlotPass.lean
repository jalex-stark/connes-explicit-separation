import Connes.GapFormal.SlotCentered

/-! costfirst.tex. The pass outputs carry no shared information. -/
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

local notation "SharedLaw" => (U (Shared F))
local notation "Personal" => (U (Private F))
variable (d : Control F) (f g : Prompt F → ℝ)

/-- Indicator of the pilots that use shared information (sec:intermediate). -/
def mask (v : Private F) : ℝ := if play d v.1 = .skip then 0 else 1
/-- Contribution of a skipped pilot to a question observable (sec:intermediate). -/
def cost (v : Private F) : ℝ := if play d v.1 = .skip then f (showTo d 0 v) else 0
/-- Mean question observable conditional on the shared seed (sec:intermediate). -/
def conditional (s : Shared F) := (Personal).E fun v => f (showTo d s v)

/-- The mean square mask equals the probability of an active pilot (sec:intermediate). -/
lemma mask_E : (Personal).E (fun v => (mask d v)^2) = 1-passRate := by
  rw [Wire.uniform_prod]
  dsimp only [mask]
  simp only [Draw.const,pilots d,lot_E,play_cast]
  have k (j : Step) : Mode.prior j ≠ .skip := by intro h; cases h
  simp only [if_neg (by decide : Mode.line ≠ .skip),if_neg (by decide : Mode.full ≠ .skip),
    if_neg (k _),Draw.const]
  norm_num [lineRate,fullRate,prefixRate,passRate]

omit [Fintype F] in
/-- Remove the private skipped contribution to isolate the active part (sec:intermediate). -/
lemma variable_part (s : Shared F) (v : Private F) :
    mask d v*f (showTo d s v) = f (showTo d s v)-cost d f v := by
  by_cases k : play d v.1 = .skip
  · simp [mask,cost,showTo,k,flag,cover]
  simp [mask,cost,k]

/-- The private branch contracts the second moment of a centered conditional mean
(sec:intermediate). -/
theorem contract (h : (SharedLaw).E (conditional d f) = 0) :
    (SharedLaw).E (fun s => (conditional d f s)^2) ≤
    (1-passRate)*(SharedLaw).E (conditional d (fun x => (f x)^2)) := by
  refine (cc _ _ h ((Personal).E (cost d f))).trans ?_
  rw [← Draw.scale]
  exact Draw.mono _ fun s => private_pass _ (fun v => f (showTo d s v))
    (mask d) (cost d f) _ (mask_E d) (variable_part d f s)

#print axioms mask_E
#print axioms contract
end MIPStar.GapFormal.ScalePrice.First.Slot

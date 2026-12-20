import Connes.GapFormal.SlotGame

/-! costfirst.tex. A common private tape for all unused aliases on a side. -/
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

local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

/-- Unused local flag, data and padding fields (sec:intermediate). -/
abbrev Spare (F : Type) := F × Geo F × Pad F
/-- Common private choices for all possible modes on one side (sec:intermediate). -/
abbrev Tape (F : Type) := Alias × Spare F × V F

/-- Reorder the local fields into pilot, spare fields and line data (sec:intermediate). -/
def arrange : (F × Spare F × Bearing F) ≃ Private F where
  toFun z := (z.1,(z.2.2.1,z.2.1.1),z.2.2.2,z.2.1.2)
  invFun z := (z.1,(z.2.1.2,z.2.2.2),z.2.1.1,z.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (d : Control F)

/-- Reconstruct a private seed using the active mode and line parameters (sec:intermediate). -/
def chosen (a : Tape F) (m : Mode) (b : Bearing F) :=
  arrange (castMode d a.1 m,a.2.1,if m = .line then b.1 else a.2.2,b.2)

/-- Replacing an irrelevant direction leaves its uniform law unchanged (sec:intermediate). -/
lemma dummy (m : Mode) (f : Bearing F → ℝ) :
    (Pts).E (fun u => (Dirs).E fun b =>
      f (if m = .line then b.1 else u,b.2)) = (Dirs).E f := by
  by_cases k : m = .line
  · simp only [if_pos k,Draw.const]
  simp only [if_neg k,Wire.uniform_prod (X:=V F) (Y:=F),Draw.const]

/-- Factor the private law into the fixed choices, mode and line data (sec:intermediate). -/
theorem tape (f : Private F → ℝ) :
    (U (Private F)).E f =
    (U (Tape F)).E (fun a => lot.E fun m => (Dirs).E fun b => f (chosen d a m b)) := by
  rw [← Wire.uniform_equiv arrange f,Wire.uniform_prod,pilots d,Wire.uniform_prod
    (X:=Alias) (Y:=Spare F × V F)]
  refine Draw.cong _ fun a => ?_
  rw [Wire.uniform_prod (X:=Spare F) (Y:=V F)]
  simp only [Wire.uniform_prod (X:=Spare F) (Y:=Bearing F)]
  rw [Draw.flip lot]
  refine Draw.cong _ fun t => ?_
  rw [Draw.flip (Pts) lot]
  refine Draw.cong _ fun m => ?_
  exact (dummy m (fun b => f (arrange (castMode d a m,t,b)))).symm

#print axioms dummy
#print axioms tape
end MIPStar.GapFormal.ScalePrice.First.Slot

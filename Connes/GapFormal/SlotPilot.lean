import Connes.GapFormal.SlotPlan

/-! costfirst.tex. Conditional aliases and exact probabilities of all four pilot intervals. -/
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


/-- Distribution of modes induced by a uniform pilot code (sec:intermediate). -/
def lot := (U Codes).map kind

/-- Split the uniform code average into four classes (sec:intermediate). -/
lemma split_code (f : Codes → ℝ) :
    (U Codes).E f =
      lineRate*(U (Fin 730)).E (fun i => f (.inl i))+
      fullRate*(U (Fin 425)).E (fun i => f (.inr (.inl i)))+
      prefixRate*(U (Fin 3)).E (fun i =>
        (U Step).E fun j => f (.inr (.inr (.inl (i,j)))))+
      passRate*(U (Fin 434)).E (fun i => f (.inr (.inr (.inr i)))) := by
  simp only [Draw.E,Draw.uniform,count,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Step,Fintype.card_fin,Nat.cast_ofNat,← mul_sum,lineRate,fullRate,prefixRate,passRate]
  ring

/-- Compute the four exact mode probabilities including the uniform stage (sec:intermediate). -/
theorem lot_E (f : Mode → ℝ) :
    lot.E f =
      lineRate*f .line+fullRate*f .full+prefixRate*(U Step).E (fun j => f (.prior j))+
      passRate*f .skip := by
  rw [lot,Draw.map_E,split_code]
  simp only [kind,Draw.const]

/-- Produce a uniform code by sampling a mode and its internal choices (sec:intermediate). -/
lemma tickets (f : Codes → ℝ) :
    (U Codes).E f = (U (Fin 730 × Fin 425 × Fin 3 × Fin 434)).E (fun a =>
      lot.E fun m => f (ticket (a.1,a.2.1,a.2.2.1,a.2.2.2,0) m)) := by
  rw [split_code]
  simp only [Wire.uniform_prod,lot_E,Draw.add,Draw.scale,ticket,Draw.const]

variable (d : Control F)
/-- Produce a uniform pilot entry with the prescribed mode distribution (sec:intermediate). -/
theorem pilots (f : F → ℝ) :
    (U F).E f = (U Alias).E (fun a => lot.E fun m => f (castMode d a m)) := by
  rw [← Wire.uniform_equiv d.pilot.symm f,Wire.uniform_prod,Draw.flip]
  simp only [tickets,Wire.uniform_prod]
  simp only [castMode]
  rw [Draw.flip]
  refine Draw.cong _ fun i => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun j => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun k => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun a => Draw.cong _ fun h => ?_
  rfl

/-- Separate a uniform flag entry into a fair bit and the other bits (sec:intermediate). -/
theorem flags (f : F → ℝ) :
    (U F).E f = (U High).E fun a => (U Bool).E fun b => f (castBit d a b) := by
  rw [← Wire.uniform_equiv d.flag.symm f,Wire.uniform_prod,Draw.flip]
  rfl

#print axioms lot_E
#print axioms pilots
#print axioms flags
end MIPStar.GapFormal.ScalePrice.First.Slot

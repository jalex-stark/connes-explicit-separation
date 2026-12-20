import Connes.GapFormal.WiringMask

/-! costfirst.tex. Checking the multiplexed geometry at every pilot. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}


variable (d : Control F) (w : Shared F) (p : Private F)

omit [Field F] in
/-- The coordinatewise selection gives the exact padded challenge prefix (sec:intermediate). -/
lemma mixed (j : Step) (z v : V F) :
    (fun i => if i < j then z i else v i) =
      Slot.extendPast j (Stage.past j z) v := by
  funext i
  unfold Slot.extendPast
  by_cases h : i < j
  · rw [if_pos h,dif_pos (show i.val < j.val from h)]
    rfl
  rw [if_neg h,dif_neg (show ¬i.val < j.val from h)]

/-- The selected geometry agrees with the slot question for every pilot mode (sec:intermediate). -/
lemma covers :
    merge (Slot.play d p.1) (Slot.bit d w.1.1)
      (shifted (Slot.play d p.1) w.2 p.2.2.1 (Slot.raw p)) (Slot.fill p) =
    Slot.cover d w p := by
  unfold Slot.cover
  cases h : Slot.play d p.1 with
  | line =>
    cases Slot.bit d w.1.1 <;>
      simp [merge,shifted,address,kind,sharedWeight,shown,Slot.single,Slot.insert,
        Arc.key,Wide.through,Slot.bearing] <;> rfl
  | full => simp [merge,shifted,address,kind,sharedWeight,shown]
  | skip => simp [merge,address,kind,sharedWeight,shown]
  | prior j =>
    simp [merge,shifted,address,kind,sharedWeight,shown,Slot.masked,mixed]

#print axioms covers
end MIPStar.GapFormal.ScalePrice.Wiring

import Connes.GapFormal.WiringChoices

/-! costpacked.tex. Actual offer to the older game from each endpoint. -/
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

variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}

/-- The stamped index selects the actual offer from the candidates (sec:packed). -/
lemma selected (s : Slot.Seed F) (y : Answer F) :
    lookup (candidates r e c d i s y) (selectBranch i (stamp d s)) =
    actual r e c d i s y := by
  rw [selectBranch,owns,owns,actual,Slot.actual]
  by_cases h : Slot.keep d s
  · rw [if_pos ((live_iff d s).mpr h),if_pos h,candidates,routes]
    cases i <;> rfl
  rw [if_neg (mt (live_iff d s).mp h),if_neg h]
  cases i <;> rfl

/-- Route the selected offer using 21 controlled choices (sec:packed). -/
lemma output (l : Active a d s) (k : ∀ j, View a (fun x => candidates r e c d i (s x) (y x) j)) :
    Can a (21*4) (fun b => View b (fun x => actual r e c d i (s x) (y x))) := by
  have u := dispatch r (f:=fun x => candidates r e c d i (s x) (y x))
    (l.2.map (selectBranch i)) k
  exact u.map fun _ _ p => p.congr (fun x => selected r e c d i (s x) (y x))

omit [CharP F 2] [Fintype F] [Algebra (ZMod 2) F] in
/-- A visible point also gives its singleton representation (sec:packed). -/
lemma point {f : X → F} (h : Seen a f) : View a (fun x => Slot.singleton (f x)) :=
  (h.view.pair (View.const _)).pair (View.const _)

#print axioms selected
#print axioms output
end MIPStar.GapFormal.ScalePrice.Wiring

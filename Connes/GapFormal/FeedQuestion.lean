import Connes.GapFormal.FeedExpose

/-! costfirst.tex. Identification with the question sampler of the slot game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] (d : Control F) (i : Side)

omit [Field F] in
/-- The adaptive flag selector recovers the visible flag (sec:intermediate). -/
lemma flag_eq (s : Shared F) (v : Private F) :
    byMode (play d v.1) s.1 v.2.1.2 = flag d s v := by
  unfold flag
  cases play d v.1 <;> rfl

/-- The one-slot sampler agrees with the original question function (sec:intermediate). -/
lemma actual_ask (v : Vault F) : (one d i).ask v = ask d i (seed v) := by
  let s := (seed v).1
  let x := Slot.take i (seed v)
  let y := byMode (play d x.1) s.1 x.2.1.2
  have e : (one d i).ask v = (x.1,(raw x,y),
      expose (play d x.1) (bit d y) (raw x) (s.2,x.2.2)) := by
    dsimp only [y,x,s]
    cases i <;> rfl
  rw [e,show y = flag d s x from flag_eq d s x]
  exact congrArg (fun z => (x.1,(raw x,flag d s x),z,Slot.tail x)) (expose_eq d s x)

/-- Every coordinate of the repeated sampler is the specified physical prompt (sec:intermediate). -/
lemma question (s : Board F) (j : J) : (plan d i).ask s j = ask d i (seed (s j)) :=
  actual_ask d i _

#print axioms actual_ask
#print axioms question
end MIPStar.GapFormal.ScalePrice.Feed

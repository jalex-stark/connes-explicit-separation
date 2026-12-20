import Connes.GapFormal.FeedBoard

/-! costfirst.tex. Recovering the exact private filler and coincident prefix fields. -/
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
/-- Identify geometry data from the individual fields (sec:intermediate). -/
lemma geo_ext {x y : Geo F} (a : x.1.1 = y.1.1) (b : x.1.2 = y.1.2)
    (c : x.2.1 = y.2.1) (d : x.2.2.1 = y.2.2.1) (e : x.2.2.2 = y.2.2.2) :
    x = y := Prod.ext (Prod.ext a b) (Prod.ext c (Prod.ext d e))

/-- The linear prefix mask gives precisely the filled prefix vector (sec:intermediate). -/
lemma pref (j : Step) (z w : V F) :
    before j z + (w - before j w) = extendPast j (past j z) w := by
  funext k
  by_cases h : k < j
  · rw [extendPast,dif_pos (show k.val < j.val from h)]
    simp [before,h,past]
  rw [extendPast,dif_neg (show ¬k.val < j.val from h)]
  simp [before,h]

/-- Linear geometry exposure agrees with the actual local masking rule (sec:intermediate). -/
lemma expose_eq (s : Shared F) (v : Private F) :
    (expose (play d v.1) (bit d (flag d s v)) (raw v) (s.2,v.2.2)).1 =
      cover d s v := by
  unfold cover flag
  cases e : play d v.1 with
  | line =>
    cases b : bit d s.1.1 <;> apply geo_ext <;>
      simp [expose,mask,pick,onLine,Slot.single,Arc.key,Slot.insert,through,bearing,Slot.fill]
  | full => simp [expose,mask,onLine]
  | prior j =>
    apply geo_ext <;> simp [expose,mask,onLine,masked,Slot.fill,pref]
  | skip => simp [expose,mask,onLine,Slot.fill]

#print axioms pref
#print axioms expose_eq
end MIPStar.GapFormal.ScalePrice.Feed

import Connes.GapFormal.SlotReply

/-! costfirst.tex. Consequences of equal visible prompts. -/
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


variable (d : Control F) {s t : Shared F} {v x : Private F}

/-- Information common to two seeds producing the same visible prompt (sec:intermediate). -/
structure Shown (s t : Shared F) (v x : Private F) : Prop where
  pilot : play d v.1 = play d x.1
  direction : raw v = raw x
  line : play d v.1 = .line → s.1.1 = t.1.1 ∧
    s.2.2.2.1-v.2.2.1 • raw v = t.2.2.2.1-x.2.2.1 • raw v
  full : play d v.1 = .full → s.1.2 = t.1.2 ∧ s.2 = t.2

omit [Fintype F]
/-- Equal prompts imply all the mode-specific shared data conditions (sec:intermediate). -/
lemma on_screen (h : showTo d s v = showTo d t x) : Shown d s t v x := by
  have k := congrArg Prod.fst h
  change v.1 = x.1 at k
  have l := congrArg dir h
  change raw v = raw x at l
  have f := congrArg (fun q => q.2.1.2) h
  change flag d s v = flag d t x at f
  have a := congrArg word h
  change cover d s v = cover d t x at a
  refine ⟨congrArg _ k,l,?_,?_⟩
  · intro b
    have m := congrArg (fun z => z.2.2.1) a
    simpa only [flag,cover,← k,b,single,Wide.through,bearing,← l] using And.intro f m
  · intro b
    simpa only [flag,cover,← k,b] using And.intro f a

namespace Shown
variable {d} {y w : Private F} (h : Shown d s t v x) (k : Shown d s t w y)
include h k

/-- Two equal pairs of line prompts determine both parameters under the rank condition
(sec:intermediate). -/
lemma lines (a : play d v.1 = .line) (b : play d w.1 = .line)
    (i : independent (raw v) (raw w)) :
    v.2.2.1 = x.2.2.1 ∧ w.2.2.1 = y.2.2.1 :=
  origin i (h.line a).2 (k.line b).2

/-- A regular line prompt and a full prompt determine all data needed for alignment
(sec:intermediate). -/
lemma aligned (a : play d v.1 = .line) (b : play d w.1 = .full)
    (i : regular (raw v)) :
    s.1.1 = t.1.1 ∧ s.1.2 = t.1.2 ∧ s.2 = t.2 ∧ v.2.2.1 = x.2.2.1 := by
  obtain ⟨g,l⟩ := h.line a
  obtain ⟨m,n⟩ := k.full b
  rw [n] at l
  exact ⟨g,m,n,current i l⟩

end Shown
#print axioms on_screen
#print axioms Shown.lines
#print axioms Shown.aligned
end MIPStar.GapFormal.ScalePrice.First.Slot

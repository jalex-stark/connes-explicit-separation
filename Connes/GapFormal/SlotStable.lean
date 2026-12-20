import Connes.GapFormal.SlotSame

/-! costfirst.tex. The seed-based summaries agree for all witnesses of a prompt pair. -/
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
/-- Pair of answer maps into the common triple alphabet (sec:intermediate). -/
abbrev Test (F : Type) := (Answer F → Triple F) × (Answer F → Triple F)

/-- Comparison maps determined by the shared data and line parameters (sec:intermediate). -/
def compareAt (s : Shared F) (x y : F) (m n : Mode) : Test F :=
  (summary r e c false (bit d s.1.1) (bit d s.1.2) s.2 x m n,
    summary r e c true (bit d s.1.1) (bit d s.1.2) s.2 y n m)

/-- Rank condition on the two modes and directions at a seed (sec:intermediate). -/
def keep (s : Seed F) :=
  includePair (raw s.2.1) (raw s.2.2) (play d s.2.1.1) (play d s.2.2.1)
/-- Comparison before checking the direction ranks (sec:intermediate). -/
def idealTest (s : Seed F) :=
  compareAt r e c d s.1 s.2.1.2.2.1 s.2.2.2.2.1 (play d s.2.1.1) (play d s.2.2.1)
/-- Use the trivial comparison on exceptional rank pairs (sec:intermediate). -/
def actual (s : Seed F) : Test F :=
  if keep d s then idealTest r e c d s else 0

/-- The required visible fields determine the comparison for every retained pair
(sec:intermediate). -/
lemma same_test {s t : Shared F} {v w x y : Private F}
    (h : Shown d s t v x) (k : Shown d s t w y)
    (i : includePair (raw v) (raw w) (play d v.1) (play d w.1)) :
    compareAt r e c d s v.2.2.1 w.2.2.1 (play d v.1) (play d w.1) =
    compareAt r e c d t x.2.2.1 y.2.2.1 (play d v.1) (play d w.1) := by
  cases a : play d v.1 <;> cases b : play d w.1 <;> try rfl
  all_goals rw [a,b] at i
  · obtain ⟨m,n⟩ := h.lines k a b i
    rw [m,n]
    rfl
  · obtain ⟨u,l,m,n⟩ := h.aligned k a b i
    unfold compareAt
    rw [u,l,m,n]
    rfl
  · obtain ⟨u,l,m,n⟩ := k.aligned h b a i
    unfold compareAt
    rw [u,l,m,n]
    rfl
  · unfold compareAt
    rw [(h.full a).2]
    rfl
  · unfold compareAt
    rw [(k.full b).2]
    rfl

/-- The actual comparison depends only on the two visible questions (sec:intermediate). -/
theorem stable (s t : Seed F)
    (a : ask d false s = ask d false t) (b : ask d true s = ask d true t) :
    actual r e c d s = actual r e c d t := by
  have h := on_screen d (s:=s.1) (t:=t.1) (v:=s.2.1) (x:=t.2.1) a
  have k := on_screen d (s:=s.1) (t:=t.1) (v:=s.2.2) (x:=t.2.2) b
  have p : keep d s = keep d t := by rw [keep,keep,h.direction,k.direction,h.pilot,k.pilot]
  unfold actual
  by_cases i : keep d s
  · rw [if_pos i,if_pos (p ▸ i),idealTest,idealTest,← h.pilot,← k.pilot]
    exact same_test r e c d h k i
  simp [← p,i]

#print axioms stable
end MIPStar.GapFormal.ScalePrice.First.Slot

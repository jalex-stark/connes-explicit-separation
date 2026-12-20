import Connes.GapFormal.SlotTyped

/-! costfirst.tex. Honest play in all ordered modes. -/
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

variable (q : Fintype.card F = 2^18)
include q in
/-- The two honest summaries coincide in all ordered pairs of modes (sec:intermediate). -/
lemma coincide (t o : Bool) (z : Geo F) (v w : Bearing F)
    (a b : Record F) (m n : Mode)
    (h : m ≠ .skip → n ≠ .skip → Compatible e
      (place z (role false t o m)) (place z (role true t o n)) a b) :
    summary r e c false t o z v.2 m n (jointReply r e c false t o z v a m) =
    summary r e c true t o z w.2 n m (jointReply r e c true t o z w b n) := by
  cases m <;> cases n <;> simp only [summary]
  · have k := (h (by decide) (by decide)).1 rfl
    rw [k]
    simp only [jointReply,at_through]
  · simp only [jointReply,at_through,read_store,finish,Bool.not_false]
    by_cases ht : t = facing true o
    · subst t
      rw [(h (by decide) (by decide)).1 rfl]
    · simp only [if_neg ht]
  · simp only [jointReply,at_through,read_store,finish,Bool.not_true]
    by_cases ht : t = facing false o
    · subst t
      rw [(h (by decide) (by decide)).1 rfl]
    · simp only [if_neg ht]
  · simp only [jointReply,read_store]
    exact congrArg singleton (match_script r e c q z o a b (h (by decide) (by decide)))
  · simp only [jointReply,read_store,read_short,correct,Bool.not_true]
    rw [(h (by simp) (by simp)).1 rfl]
  · simp only [jointReply,read_store,read_short,correct,Bool.not_false]
    rw [(h (by simp) (by simp)).1 rfl]

#print axioms coincide
end MIPStar.GapFormal.ScalePrice.First.Slot

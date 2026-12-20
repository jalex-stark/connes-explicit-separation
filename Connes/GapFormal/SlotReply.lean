import Connes.GapFormal.SlotException

/-! costfirst.tex. Three repeated-field summaries from a single 460-element answer. -/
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


/-- Allocate disjoint coordinates to transcript claims and hashes (sec:intermediate). -/
def slot : Node ⊕ Step ↪ Fin 460 where
  toFun
    | .inl i => ⟨i.val,by omega⟩
    | .inr i => ⟨154+i.val,by omega⟩
  inj' := by
    rintro (i|i) (j|j) h <;> have k := congrArg Fin.val h <;> dsimp at k
    · exact congrArg _ (Fin.ext k)
    · omega
    · omega
    · exact congrArg _ (Fin.ext (Nat.add_left_cancel k))

/-- Use the first 69 coordinates for a prefix polynomial (sec:intermediate). -/
def front : Fin 69 ↪ Fin 460 := Fin.castLEEmb (by decide)
/-- Read a full transcript from a 460-element answer (sec:intermediate). -/
def chain (a : Answer F) : Chain F := (fun i => a (slot (.inl i)),fun i => a (slot (.inr i)))
/-- Read a short coefficient report from the same answer type (sec:intermediate). -/
def report (a : Answer F) : Report F := fun i => a (front i)
/-- Store the node claims and stage hashes with zero filler (sec:intermediate). -/
def store (b : Chain F) : Answer F := Function.extend slot (Sum.elim b.1 b.2) 0
/-- Store the polynomial coefficients with zero filler (sec:intermediate). -/
def short (v : Report F) : Answer F := Function.extend front v 0

omit [Fintype F]
/-- Recover the full transcript after storage (sec:intermediate). -/
lemma read_store (b : Chain F) : chain (store b) = b := by
  exact Prod.ext (funext fun i => slot.injective.extend_apply (Sum.elim b.1 b.2) 0 (.inl i))
    (funext fun i => slot.injective.extend_apply (Sum.elim b.1 b.2) 0 (.inr i))

/-- Recover the coefficient report after storage (sec:intermediate). -/
lemma read_short (v : Report F) : report (short v) = v :=
  funext fun i => front.injective.extend_apply _ _ i

/-- Encode one scalar in the common triple alphabet (sec:intermediate). -/
def singleton (x : F) : Triple F := ((x,0),0)

/-- The single scalar encoding is injective (sec:intermediate). -/
lemma singleton_inj : Function.Injective (singleton (F:=F)) :=
  fun _ _ k => congrArg (fun a : Triple F => a.1.1) k

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)

/-- Select the comparison triple for the two pilot modes (sec:intermediate). -/
def summary (i t o : Bool) (z : Geo F) (s : F) (m n : Mode) (a : Answer F) : Triple F :=
  match m,n with
  | .line,.line => singleton (readAt s a)
  | .line,.full => if t = facing (!i) o then
      singleton (payload r e c t z.1 z.2.1 z.2.2.1 (readAt s a)) else 0
  | .full,.line => if t = facing i o then singleton (Arc.last (chain a)) else 0
  | .full,.full => singleton (Arc.init (chain a))
  | .full,.prior j => triple j (chain a)
  | .prior j,.full => supply r.sym (z.2.2.1 j) z.2.2.2 (report a)
  | _,_ => 0

/-- Keep line comparisons only when their required rank tests hold (sec:intermediate). -/
def includePair (x y : V F) : Mode → Mode → Prop
  | .line,.line => independent x y
  | .line,.full => regular x
  | .full,.line => regular y
  | _,_ => True

#print axioms read_store
#print axioms read_short
#print axioms summary
end MIPStar.GapFormal.ScalePrice.First.Slot

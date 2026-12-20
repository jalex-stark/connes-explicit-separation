import Connes.GapFormal.SlotHonest

/-! costfirst.tex. The honest pilot uses only the visible typed address. -/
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

/-- An old address paired with its role bit (sec:intermediate). -/
abbrev Typed (F : Type) := Bool × Addr F

/-- Select the old role from the visible mode and flag (sec:intermediate). -/
def side (i t : Bool) : Mode → Bool
  | .line => t
  | .full => facing i t
  | .prior _ => facing (!i) t
  | .skip => t

/-- Obtain the typed address from one visible prompt (sec:intermediate). -/
def query (i : Bool) (v : Prompt F) : Typed F :=
  let t := side i (tag d v) (mode d v)
  (t,key t (word v).1)

/-- Compute a physical response locally from an old record (sec:intermediate). -/
def localReply (i : Bool) (v : Prompt F) (a : Record F) : Answer F :=
  let t := (query d i v).1
  let z := word v
  match mode d v with
  | .line => restriction r e (atLine v) a
  | .full => store (script r e c t z a)
  | .prior j => short (prefixReply r e c t z.1 z.2.1 a j (past j z.2.2.1))
  | .skip => 0

/-- Determine the local role from the active shared flags (sec:intermediate). -/
def role (i t o : Bool) (m : Mode) := side i (if m = .line then t else o) m

/-- Pair the chosen role with its corresponding shared address (sec:intermediate). -/
def place (z : Geo F) (t : Bool) : Typed F := (t,key t z.1)

/-- Express the honest answer directly in terms of the shared data and private line
(sec:intermediate). -/
def jointReply (i _t o : Bool) (z : Geo F) (v : Bearing F) (a : Record F) :
    Mode → Answer F
  | .line => restriction r e (through z.2.2.1 v) a
  | .full => store (script r e c (facing i o) z a)
  | .prior j => short (prefixReply r e c (facing (!i) o) z.1 z.2.1 a j (past j z.2.2.1))
  | .skip => 0

omit [Field F] [Fintype F] in
/-- Reading a replaced address at its role recovers the inserted address (sec:intermediate). -/
lemma key_insert_slot (t : Bool) (x : Addr F) (p : First.Pair F) : key t (insert t x p) = x := by
  cases t <;> rfl

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- The local query agrees with the typed address selected from the seed (sec:intermediate). -/
lemma query_at (i : Bool) (s : Shared F) (v : Private F) (h : play d v.1 ≠ .skip) :
    query d i (showTo d s v) =
      place s.2 (role i (bit d s.1.1) (bit d s.1.2) (play d v.1)) := by
  cases hl : play d v.1 <;>
    simp only [query,showTo,mode,tag,word,flag,cover,hl,role,side,place,
      single,masked,key_insert_slot,reduceCtorEq,ite_false,ite_true]
  exact False.elim (h hl)

/-- The locally computed answer agrees with the seed expression (sec:intermediate). -/
lemma local_at (i : Bool) (s : Shared F) (v : Private F) (a : Record F) :
    localReply r e c d i (showTo d s v) a =
      jointReply r e c i (bit d s.1.1) (bit d s.1.2) s.2 (bearing v) a (play d v.1) := by
  cases hl : play d v.1 <;>
    simp only [localReply,query,atLine,showTo,mode,tag,word,flag,dir,cover,hl,side,
      single,masked,extracted,jointReply,bearing,through]

#print axioms query_at
#print axioms local_at
end MIPStar.GapFormal.ScalePrice.First.Slot

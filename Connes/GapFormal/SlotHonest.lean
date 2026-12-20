import Connes.GapFormal.SlotCorr

/-! costfirst.tex. Local line, prefix and transcript readouts from an old record. -/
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

open SumTest (Degree)

/-- Reply on a visible line (sec:intermediate). -/
def restriction (l : Lines F) (a : Record F) : Answer F :=
  (Degree.letters (legal r e a l.2 l.1)).choose

omit [Fintype F] in
/-- The honest restricted answer evaluates to the label at the common point (sec:intermediate). -/
lemma at_through (z : V F) (v : Bearing F) (a : Record F) :
    readAt v.2 (restriction r e (through z v) a) =
      read (some (encode r e a)) z := by
  have h := (Degree.letters (legal r e a v.1 (z-v.2 • v.1))).choose_spec v.2
  refine h.trans ?_
  rw [Wide.shift,sub_add_cancel]
  simp only [read,label,Option.getD,encode]

/-- Payload computed from an honestly encoded record (sec:intermediate). -/
def honestH (t : Bool) (p : First.Pair F) (w : Weight F) (a : Record F) :=
  polyH r e c t p w (some (encode r e a))

/-- Fix just one coefficient list per prefix, without looking at the suffix or the key
(sec:intermediate). -/
def prefixReply (t : Bool) (p : First.Pair F) (w : Weight F) (a : Record F)
    (j : Step) (x : Past F j) : Report F :=
  (reportable r.sym j (honestH r e c t p w a) x (small r e c t p w a)).choose

/-- The full pilot gives the 154 claims and the hashes of the 153 prefix answers
(sec:intermediate). -/
def script (t : Bool) (z : Geo F) (a : Record F) : Chain F :=
  (claims r.sym (honestH r e c t z.1 z.2.1 a) z.2.2.1,fun j =>
    Power.linear z.2.2.2 (prefixReply r e c t z.1 z.2.1 a j (past j z.2.2.1)))

/-- An honest prefix report supplies the transcript triple at each stage (sec:intermediate). -/
lemma correct (t : Bool) (z : Geo F) (a : Record F) (j : Step) :
    triple j (script r e c t z a) = supply r.sym (z.2.2.1 j) z.2.2.2
      (prefixReply r e c t z.1 z.2.1 a j (past j z.2.2.1)) := by
  have h := (reportable r.sym j (honestH r e c t z.1 z.2.1 a)
    (past j z.2.2.1) (small r e c t z.1 z.2.1 a)).choose_spec
  simp only [script,triple,supply,Stage.checksum,prefixReply,h,Stage.prior,Stage.current]

/-- The initial transcript claim is the full weighted grid sum (sec:intermediate). -/
lemma start (t : Bool) (z : Geo F) (a : Record F) :
    Arc.init (script r e c t z a) = First.total r e c t z.1 (some (encode r e a)) z.2.1 :=
  by
    simp only [script,Arc.init,initial,First.total,honestH]
    refine sum_congr rfl fun u _ => ?_
    rw [show Stage.grid r.sym u = First.grid r u from rfl]

/-- The terminal transcript claim is the honest payload evaluation (sec:intermediate). -/
lemma finish (t : Bool) (z : Geo F) (a : Record F) :
    Arc.last (script r e c t z a) =
    payload r e c t z.1 z.2.1 z.2.2.1 (read (some (encode r e a)) z.2.2.1) :=
  terminal r.sym (honestH r e c t z.1 z.2.1 a) z.2.2.1

#print axioms at_through
#print axioms correct
#print axioms start
#print axioms finish
end MIPStar.GapFormal.ScalePrice.First.Slot

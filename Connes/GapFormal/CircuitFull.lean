import Connes.GapFormal.CircuitDigits

/-! costpacked.tex. Taking the full linear view of a mixed record. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

namespace Input
variable {m n : ℕ} {A B : Type} (l : Input F A m) (r : Input F B n)
    {a b : Bank F X} {u : X → A} {v : X → B}

variable [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

/-- Require all linear observations of the input to be available (sec:packed). -/
def Full := View l.bank id

variable {l r}
/-- Read an available input value through its full layout (sec:packed). -/
lemma Full.get (k : l.Full) (h : l.Has a u) : View a u := (View.pull k u).mono h

/-- Products of full layouts are full (sec:packed). -/
lemma Full.prod (k : l.Full) (t : r.Full) : (l.prod r).Full :=
  (k.get (l.prod r).has.fst).pair (t.get (l.prod r).has.snd)

/-- Repeating a full layout preserves all linear observations (sec:packed). -/
lemma Full.vec [Fintype I] (k : l.Full) : (Input.vec I l).Full := by
  unfold Full
  exact View.array (fun i => k.get (vec_at l (Input.vec I l).has i))

/-- Unrestricted coordinate arrays have full access (sec:packed). -/
lemma full_free (I : Type) [Fintype I] : (free (F:=F) I).Full :=
  View.bank _

/-- The linear field coordinate layout is full (sec:packed). -/
lemma full_fields [Fintype F] [Fintype A] (h : Width F A m) : (fields h).Full :=
  view h (fields h).has

/-- The binary coordinate layout is full (sec:packed). -/
lemma full_bits [Algebra (ZMod 2) F] (e : First.Frame F) : (bits e).Full :=
  (unpacked (bits e).has).seen.view

end Input
#print axioms Input.Full.prod
#print axioms Input.Full.vec
#print axioms Input.full_bits
end MIPStar.GapFormal.ScalePrice.Circuit

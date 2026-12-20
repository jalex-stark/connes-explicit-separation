import Connes.GapFormal.CircuitParallel

/-! costpacked.tex. A cell with a forced value makes its first three powers available. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

variable {a b c : Bank F X} {f g : X → F}

/-- The value occurs as an individual cell (sec:packed). -/
def Stored (a : Bank F X) (f : X → F) := ∃ i, ∀ x, a.val x i = f x

namespace Stored
omit [Field F] in
/-- Stored cells remain available after enlargement (sec:packed). -/
lemma mono (h : Stored a f) (k : a ≤ b) : Stored b f := by
  obtain ⟨i,t⟩ := h
  obtain ⟨p,s⟩ := k
  exact ⟨p i,fun x => (congrFun (s x) i).trans (t x)⟩

/-- A stored value can be read by a cubic formula (sec:packed). -/
lemma seen (h : Stored a f) : Seen a f := by
  obtain ⟨i,t⟩ := h
  exact (Seen.read a i).congr t

/-- Read an allowed power of a stored value (sec:packed). -/
lemma pow (h : Stored a f) (k : Fin 4) : Seen a (fun x => f x ^ k.val) := by
  obtain ⟨i,t⟩ := h
  exact (Seen.power a i k).congr fun x => by rw [t]

/-- Read the square of a stored value (sec:packed). -/
lemma sq (h : Stored a f) : Seen a (fun x => f x ^ 2) := h.pow 2
/-- Read the cube of a stored value (sec:packed). -/
lemma cube (h : Stored a f) : Seen a (fun x => f x ^ 3) := h.pow 3
end Stored

/-- Allocate one cell holding a specified field expression (sec:packed). -/
def single (f : X → F) : Bank F X where
  I := Unit
  val x _ := f x

/-- A function of one symbol, admissible at every cell index (sec:packed). -/
def Unary (p : F → F) := ∀ {I : Type} (i : I), Formula (fun v => p (v i))

#print axioms Stored.mono
#print axioms Stored.cube
end MIPStar.GapFormal.ScalePrice.Circuit

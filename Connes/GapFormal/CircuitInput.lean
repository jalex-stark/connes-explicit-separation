import Connes.GapFormal.CircuitSelect

/-! costcircuit.tex. Change of input variables and unrestricted field groups. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]


namespace Bank
variable (a : Bank F X) (f : Y → X)

/-- Reinterpret a bank along a change of input variables (sec:packing). -/
def pull : Bank F Y where
  I := a.I
  val y := a.val (f y)

omit [Field F] in
/-- Changing input variables preserves cell count (sec:packing). -/
lemma count_pull : (a.pull f).count = a.count := rfl

end Bank
variable {a b c : Bank F X} {f g : X → F}

/-- A surjective change of variables preserves legality (sec:packing). -/
lemma Legal.pull (h : Legal a) (p : Y → X) (k : Function.Surjective p) :
    Legal (a.pull p) := by
  obtain ⟨r,g⟩ := h
  refine ⟨r,fun z => (g z).trans ?_⟩
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨y,rfl⟩ := k x
    exact ⟨y,e⟩
  · rintro ⟨y,e⟩
    exact ⟨p y,e⟩

/-- Pull a computed scalar back to the new input (sec:packing). -/
lemma Seen.pull (h : Seen a f) (p : Y → X) : Seen (a.pull p) (fun y => f (p y)) := by
  obtain ⟨r,g,k⟩ := h
  exact ⟨r,g,fun y => k (p y)⟩

/-- Pull vector observations back to the new input (sec:packing). -/
lemma View.pull {A : Type} [AddCommGroup A] [Module F A] {u : X → A} (h : View a u)
    (p : Y → X) : View (a.pull p) (fun y => u (p y)) :=
  fun l => (h l).pull p

/-- A legal storage scheme for an independent input of type X (sec:packing). -/
structure Input (F X : Type) [Field F] (n : ℕ) where
  bank : Bank F X
  legal : Legal bank
  count : bank.count ≤ n

namespace Input
variable {m n : ℕ} (l : Input F X n)

/-- Require a bank to contain the input layout of a specified value (sec:packing). -/
def Has (b : Bank F Y) (p : Y → X) := l.bank.pull p ≤ b

/-- Every layout is available from its own input bank (sec:packing). -/
lemma has : l.Has l.bank id := le_rfl

/-- Allocate unrestricted field coordinates as an input layout (sec:packing). -/
def free (I : Type) [Fintype I] : Input F (I → F) (Fintype.card I) where
  bank := ⟨I,id⟩
  legal := Legal.free Function.surjective_id
  count := le_rfl

end Input
#print axioms Legal.pull
#print axioms View.pull
#print axioms Input.free
end MIPStar.GapFormal.ScalePrice.Circuit

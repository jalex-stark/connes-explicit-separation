import Connes.GapFormal.CircuitPattern

/-! costcircuit.tex. All suffixes can share their indicators at the next level. -/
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
variable [CharP F 2] [Fintype F] (r : First.Root F)
open First (Bit pattern)
open Feed (Bits)
variable {n : ℕ}

/-- Require all bit-pattern selectors to be available as field expressions (sec:packing). -/
def Patterns (a : Bank F X) (z : X → Fin n → F) :=
  ∀ u, Seen a (fun x => pattern u (z x))

/-- Use four cells for general products or one for binary products (sec:packing). -/
def Rate (p : ℕ) (z : X → Fin n → F) := p = 4 ∨ (p = 1 ∧ ∀ x i, z x i ^ 2 = z x i)

omit [Fintype F] [CharP F 2] in
/-- The same product cost applies to every suffix (sec:packing). -/
lemma Rate.tail {p : ℕ} {z : X → Fin (n+1) → F} (h : Rate p z) :
    Rate p (fun x => Fin.tail (z x)) :=
  h.imp id (fun k => ⟨k.1,fun x i => k.2 x i.succ⟩)

variable {z : X → Fin (n+1) → F} {p : ℕ}

include r in
/-- Extend each suffix selector to both children with one multiplication (sec:packing). -/
lemma expand (e : Rate p z) (h : Seen a (fun x => z x 0))
    (k : Patterns a (fun x => Fin.tail (z x))) :
    Can a (Fintype.card (Bits n) * p) (fun b => Patterns b z) := by
  let part (u : Bits n) (x : X) := pattern u (Fin.tail (z x))
  have g (u : Bits n) : Can a p (fun b => Seen b (fun x => z x 0 * part u x)) := by
    rcases e with rfl|⟨rfl,d⟩
    · exact h.mul r (k u)
    · exact h.bitMul r (k u) (fun x => d x 0)
        (fun x => bit_pattern _ _ fun i => d x i.succ)
  refine (Can.each (R:=fun u b => Seen b (fun x => z x 0 * part u x)) g).map ?_
  intro b hb w u
  simp only [pattern_cons u]
  exact ((k (Fin.tail u)).mono hb).children (w (Fin.tail u)) _

#print axioms expand
end MIPStar.GapFormal.ScalePrice.Circuit

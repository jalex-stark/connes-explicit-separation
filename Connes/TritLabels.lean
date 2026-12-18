module

public import Connes.SquareBoard
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! TRIT §1. The two ordinary answers name entries of one fibre of
a four-way measurement. The third answer denotes the entire other fibre. -/
namespace MIPStar.Connes.Trit

open Square Win

def bit (b : Bool) : K := if b then 1 else 0

def opp (p : K) : K := if p = 0 then 1 else 0

def slot (i : K) : J := ⟨i.val,by omega⟩

def code (p i : K) : I := ⟨2*p.val + i.val,by omega⟩

def split (j : J) (a : I) : K := bit (sign a j)

/-- Choose which two answers lie in the fibre by one of the three parity bits. -/
def label (j : J) (p i : K) : I :=
  if j = 0 then code p i else if j = 1 then code i p
  else code (if i = 0 then p else opp p) i

/-- Physical side p, sign index i, in a box or magic column. -/
def box (c : Option J) (p i : K) : I := code (if c = some 1 then opp p else p) i

theorem split_label : ∀ j p i, split j (label j p i) = p := by decide
theorem label_inj : ∀ j p i q k, label j p i = label j q k → p = q ∧ i = k := by decide
theorem label_onto : ∀ j a, ∃ p i, label j p i = a := by decide
theorem box_onto : ∀ c b, ∃ p i, box c p i = b := by decide
theorem side_box : ∀ c p i, side c (box c p i) = p := by decide
theorem box_inj : ∀ c p i q k, box c p i = box c q k → p = q ∧ i = k := by decide
theorem slot_inj : ∀ i k, slot i = slot k → i = k := by decide
theorem other : ∀ p, opp (opp p) = p := by decide
theorem diff : ∀ p, opp p ≠ p := by decide

/-- The single ternary output obtained after querying the chosen fibre. -/
def answer (j : J) (p : K) (a : I) : J :=
  if a = label j p 0 then 0 else if a = label j p 1 then 1 else 2

theorem answer_slot : ∀ j p a i, answer j p a = slot i ↔ label j p i = a := by decide
theorem answer_null : ∀ j p a, answer j p a = 2 ↔ split j a ≠ p := by decide

def shade (c : Option J) (p : K) (b : I) : J :=
  if b = box c p 0 then 0 else if b = box c p 1 then 1 else 2

theorem shade_slot : ∀ c p b i, shade c p b = slot i ↔ box c p i = b := by decide
theorem shade_null : ∀ c p b, shade c p b = 2 ↔ side c b ≠ p := by decide

variable {n m : ℕ}

abbrev A (n m : ℕ) := (Fin n ⊕ Fin m) × K
abbrev B (m : ℕ) := (Fin m × I) ⊕ J

def idxA : A n m ≃ Fin ((n+m)*2) :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl K)).trans finProdFinEquiv

def idxB : B m ≃ Fin (m*4+3) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl J)).trans finSumFinEquiv

def mainQ (x : Fin n) (p : K) : A n m := (.inl x,p)
def checkQ (y : Fin m) (p : K) : A n m := (.inr y,p)
def individual (y : Fin m) (b : I) : B m := .inl (y,b)
def selector (j : J) : B m := .inr j

#print axioms box_onto
#print axioms answer_slot
#print axioms shade_null
#print axioms idxA
#print axioms idxB

end MIPStar.Connes.Trit

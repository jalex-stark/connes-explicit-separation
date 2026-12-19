import Connes.PinScore.Setup

/-! Predicate for the binary verifier. Different signed labels may share a question pair. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)

def sign (i : Fin l) (x : Fin w) : Bit :=
  if x = (s i).key.1 then (s i).key.2
  else if (x,0) ∈ (s i).tests then 0 else 1

def test : Slot l w → Slot l w → Bit → Bit → Bool
  | .inl x, .inl y, a, b =>
      if x = y then decide (a=b)
      else decide (((x,a),(y,b)) ∉ labels s ∧ ((y,b),(x,a)) ∉ labels s)
  | .inr i, .inl y, a, b => decide (a = 0 → b = sign s i y)
  | .inl x, .inr i, a, b => decide (b = 0 → a = sign s i x)
  | .inr i, .inr j, a, b =>
      if i = j then decide (a=b)
      else decide ((i+1 = j → a = 0) ∧ (j+1 = i → b = 0))

theorem test_swap (x y : Slot l w) (a b : Bit) :
    test s x y a b = test s y x b a := by
  cases x <;> cases y <;> simp [test,eq_comm,and_comm]

theorem test_self (x : Slot l w) (a b : Bit) :
    test s x x a b = decide (a=b) := by
  cases x <;> simp [test]

structure Ready : Prop where
  cycle : ∀ i : Fin l, i ≠ i+1 ∧ i+1+1 ≠ i
  present : ∀ i, (s i).tests ≠ []
  read : ∀ i, ∀ t ∈ (s i).tests, sign s i t.1 = t.2
  unique : (labels s).Nodup
  forward : ∀ z ∈ touched s, z.1 ≠ z.2 ∧ z.swap ∉ touched s

#print axioms test_swap
#print axioms test_self
#print axioms Ready
end MIPStar.Connes.PinScore

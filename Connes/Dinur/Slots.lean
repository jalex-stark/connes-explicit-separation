import Connes.Fold65Table
import Mathlib.Tactic.Linarith

/-! Finite checks used in the equality-only version of Fold65. -/
namespace MIPStar.Connes.Dinur
open Square Win Fold65
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def splitPair (x : Fin 65) (j : J) : Bool :=
  (table.slot x j 0).map Prod.fst != (table.slot x j 1).map Prod.fst

def gates := (List.finRange 65).flatMap fun x =>
  ((List.finRange 3).filter fun j => splitPair x j).map (x, ·)

def sampled (x : Fin 65) (y : Fin 45) : Bool :=
  splitPair x (table.color y)

theorem gate_count : gates.length = 56 := by decide +kernel

theorem colors_correct : ∀ x j p y f, table.slot x j p = some (y,f) →
    table.color y = j := by
  suffices a : ∀ x j p, ((table.slot x j p).map (fun t => table.color t.1)).getD j = j by
    intro x j p y f eq
    simpa [eq] using a x j p
  decide +kernel

/-- A first-row answer identifies one physical side in every color. -/
def corner (j : J) (a : I) : K :=
  if gray a = (ends j 0).1 ∨ gray a = (ends j 0).2 then 0 else 1

theorem physical_partition : ∀ j a p,
    (gray a = (ends j p).1 ∨ gray a = (ends j p).2) ↔ corner j a = p := by
  decide +kernel

theorem decode_box : ∀ (c : Option J) (a b : I),
    side c a = side c b → sign a 1 = sign b 1 → a = b := by
  intro c
  cases c with
  | none => decide +kernel
  | some c => fin_cases c <;> decide +kernel

/-- The mass change, chain cost, initial k, and answer budgets. -/
def powerLen (n m l : Nat) := n*(2*m+2*l)

def totalLen (k : Nat) :=
  powerLen 824 14000000 (powerLen 2250000 (2^44) (powerLen (3*2^33) (7*k) (2*k)))

theorem fold_sizes :
    65 + 56 = 121 ∧ 45 + 56 = 101 ∧ 121 ≤ 2^7 ∧
    6 * 121 * 101 ≤ 238 * 2^9 ∧ 267 + 9 + 9 = 285 ∧
    totalLen (2^285) < 2^357 := by decide +kernel

/-- The squared-norm triangle estimate per directed implication. -/
theorem chain {a b c d : ℝ} (h : d ≤ a+b+c) (h0 : 0 ≤ d) :
    d^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a+b+c+d by linarith),
    sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]

#print axioms gate_count
#print axioms colors_correct
#print axioms physical_partition
#print axioms decode_box
#print axioms fold_sizes
#print axioms chain
end MIPStar.Connes.Dinur

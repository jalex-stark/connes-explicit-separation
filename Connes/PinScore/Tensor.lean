import Connes.PinScore.Decode
import Connes.PinScore.Operators

/-! Tensor realization of the two active effects and the inactive effect. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open Matrix
open scoped Kronecker ComplexOrder InnerProductSpace

variable {l w : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) (hS : S.IsProjective)
variable (s : Scheme l w)

include hS in
theorem left_id (x : Slot l w) (a : Bit) :
    S.toCo.alice x a * S.toCo.alice x a = S.toCo.alice x a := by
  simp only [QStrategy.toCo, ← map_mul,← mul_kronecker_mul,hS.1 x a,mul_one]

include hS in
theorem right_id (x : Slot l w) (a : Bit) :
    S.toCo.bob x a * S.toCo.bob x a = S.toCo.bob x a := by
  simp only [QStrategy.toCo, ← map_mul,← mul_kronecker_mul,hS.2 x a,mul_one]

theorem active_zero (i : Fin l) :
    (decode S hS s).toCo.alice i 0 =
      S.toCo.alice (yes (s i).key) (s i).key.2 * S.toCo.alice (row i) 0 *
        S.toCo.alice (yes (s i).key) (s i).key.2 := by
  simp only [QStrategy.toCo,← map_mul,← mul_kronecker_mul,mul_one]
  rfl

theorem active_one (i : Fin l) :
    (decode S hS s).toCo.alice i 1 =
      S.toCo.alice (yes (s i).key) (s i).key.2 * (1-S.toCo.alice (row i) 0) *
        S.toCo.alice (yes (s i).key) (s i).key.2 := by
  rw [← left_opp]
  simp only [QStrategy.toCo,← map_mul,← mul_kronecker_mul,mul_one]
  rfl

theorem active_sum (i : Fin l) :
    (decode S hS s).toCo.alice i 0 + (decode S hS s).toCo.alice i 1 =
      S.toCo.alice (yes (s i).key) (s i).key.2 := by
  rw [active_zero,active_one,← add_mul,← mul_add,add_sub_cancel,
    mul_one,left_id S hS]

theorem inactive (i : Fin l) : (decode S hS s).toCo.alice i 2 =
    1-S.toCo.alice (yes (s i).key) (s i).key.2 := by
  have h := (decode S hS s).toCo.alice_sum i
  rw [Fin.sum_univ_succ, Fin.sum_univ_two, ← add_assoc] at h
  change (decode S hS s).toCo.alice i 0 + (decode S hS s).toCo.alice i 1 +
    (decode S hS s).toCo.alice i 2 = 1 at h
  rw [active_sum] at h
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

#print axioms left_id
#print axioms right_id
#print axioms active_zero
#print axioms active_one
#print axioms active_sum
#print axioms inactive
end MIPStar.Connes.PinScore

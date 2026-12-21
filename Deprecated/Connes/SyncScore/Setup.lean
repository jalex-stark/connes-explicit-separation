import Deprecated.Connes.EventScore.Setup

/-! The doubled game asks both players the same event or labeled question. -/
namespace MIPStar.Connes.SyncScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open EventScore (Left Right)

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

variable (G : Game X Y A B) (e : Bool ≃ B)

abbrev Both (X Y A : Type) := Corr (Right X Y A) (Right X Y A) Bool Bool

def test : Right X Y A → Right X Y A → Bool → Bool → Bool
  | .inr x, y, a, b => EventScore.predicate G e x y a (e b)
  | .inl y, .inr x, a, b => EventScore.predicate G e x (.inl y) b (e a)
  | .inl _, .inl _, a, b => decide (a=b)

theorem test_swap (x y : Right X Y A) (a b : Bool) :
    test G e x y a b = test G e y x b a := by
  rcases x with _ | (_|x) <;> rcases y with _ | (_|y)
  all_goals simp [test,EventScore.predicate,eq_comm,Bool.and_comm]

theorem test_self (x : Right X Y A) (a b : Bool) :
    test G e x x a b = decide (a=b) := by
  rcases x with _ | (_|x) <;> simp [test,EventScore.predicate]

noncomputable section

def half : Right X Y A → Right X Y A → ℝ
  | .inl _, _ => 0
  | .inr x, y => EventScore.amount G x y

theorem half_nonneg (x y : Right X Y A) : 0 ≤ half G x y := by
  cases x
  · exact le_rfl
  · exact EventScore.amount_nonneg G _ _

def verifier : Game (Right X Y A) (Right X Y A) Bool Bool where
  w x y := half G x y + half G y x
  w_nonneg x y := add_nonneg (half_nonneg G x y) (half_nonneg G y x)
  V := test G e

theorem w_swap (x y : Right X Y A) : (verifier G e).w x y = (verifier G e).w y x :=
  add_comm _ _

def oneSide (p : Both X Y A) : EventScore.Transcript X Y A B :=
  fun x y a b => p (.inr x) y a (e.symm b)

def reverse (p : Both X Y A) : Both X Y A := fun x y a b => p y x b a

end

#print axioms test_swap
#print axioms test_self
#print axioms verifier
#print axioms w_swap
end MIPStar.Connes.SyncScore

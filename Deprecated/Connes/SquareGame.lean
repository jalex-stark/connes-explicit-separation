import Connes.SquareGame
import Deprecated.Connes.SquareBoard

/-! Declarations formerly in `Connes.SquareGame` that no main theorem uses. -/

/-! LINEAR §1. A computable table. All winning tuples and all question
weights are finite lists of natural numbers in the trusted format. -/
namespace MIPStar.Connes.Square.Board

open Finset

variable {n m : ℕ} (c : Board n m)

theorem unit_le (x : Fin n) (y : Fin m) (h : y ∈ c.choices x) : 1 ≤ c.played.w x y := by
  rw [weight]
  exact_mod_cast List.count_pos_iff.mpr ((c.sampled _ _).mpr h)

#print axioms unit_le

end MIPStar.Connes.Square.Board

import Connes.WeftGame
import Deprecated.Connes.SquareGame
import Deprecated.Connes.CrownWitness

/-! Declarations formerly in `Connes.WeftGame` that no main theorem uses. -/

/-! DAWN §9. A computable table. All winning tuples and all question
weights are finite lists of natural numbers in the trusted format. -/
namespace MIPStar.Connes.Weft.Play

open Square Finset

variable {n m : ℕ} (c : Play n m)

theorem weight_pos (x : Fin n) (y : Fin m) :
    0 < c.played.w x y ↔ y ∈ c.choices x := by
  rw [weight,Nat.cast_pos,List.count_pos_iff,c.sampled]

end MIPStar.Connes.Weft.Play

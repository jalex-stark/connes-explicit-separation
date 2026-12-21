import Connes.FocusWitness

/-! FOCUS §5. Test every restricted sign using the loss of the
whole question pair on the original table. -/
namespace MIPStar.Connes.Square.Board
open Crown AltPort Matrix
noncomputable section
variable {n m b w r : ℕ} {C : ℝ} {c : Board n m}

def spec (c : Board n m) : FiniteSpec n m 4 4 (Fin n) (Fin m) :=
  ⟨Equiv.refl _,Equiv.refl _,c.samples,c.check⟩

theorem spec_game (c : Board n m) : c.spec.game = c.game := by
  unfold FiniteSpec.game
  rw [show c.spec.encode = id from rfl,List.map_id]
  rfl

end
end MIPStar.Connes.Square.Board

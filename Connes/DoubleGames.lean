module

public import Connes.DoubleFirst
public import Connes.DoubleComplete
public import Connes.HingeFlux

@[expose] public section
/-! DOUBLE §7. A 61 by 58 answer game on nine uniform pairs. -/
namespace MIPStar.Connes.Double.First
open Square Crown Braid

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- The explicit three-question game D. -/
def small := game w p Weft.Equal.board 61 58

theorem enoughA : fits p.left 61 := by decide +kernel
theorem enoughB : fits p.right 58 := by decide +kernel

theorem wins : small.coValue = 1 := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have h := transfer Weft.Equal.valid v.base.nontrivial v.base.involution v.base.central
    (Frame.magic v) (Frame.fits v)
  exact co enoughA enoughB v.base.nontrivial v.base.central h

theorem at_threshold {r : ℕ} (h : ¬ Witness (tiny r)) : Duo.Result small 61 58 (2*r+178) := by
  rw [show 2*r+178 = bits r 34 by unfold bits budget; omega]
  exact result wins (finite centers layout Weft.Equal.forces h)

/-- Separation and minimality of both question counts. -/
theorem closed : Duo.Result small 61 58 590 := by
  have h := at_threshold (r:=206) Hinge.Flux.no
  rw [show 2*206+178 = 590 by decide] at h
  exact h

/-- All nine question pairs have unit weight before normalization. -/
theorem uniform (x y : J) : small.toGame.w x y = 1 :=
  weight w p Weft.Equal.board 61 58 x y

#print axioms uniform
#print axioms enoughA
#print axioms enoughB
#print axioms wins
#print axioms closed
end MIPStar.Connes.Double.First

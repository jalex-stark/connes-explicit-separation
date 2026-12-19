import Connes.Phase3Wing.Halves
import Connes.Phase3Wing.FiberReturn
import Connes.Phase3Wing.VeinResolve
import Connes.Phase3Wing.VeinAssemble
import Connes.Phase3Wing.CleanPins
import Connes.Phase3Wing.CleanReturn
import Connes.Phase3Wing.WispReader
import Connes.Phase3Wing.NestResult

/-! Use the direct right-projection transport and both stages of
directional estimates. All rounding to dyadic prices is done here. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Crown Prism BlockWing.Span
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 61 k} {X : Fin 98 → Square.Obs d}

theorem witness (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (ht : size T = 1) (q : 12871040000000/3*δ ≤ tiny r) : Phase3Gap.Point.Witness (tiny r) := by
  obtain ⟨g,u⟩ := Vein.registers good Vein.first Vein.second all_done n ev
  have e := Vein.finish ev n g
  obtain ⟨t,b⟩ := Vein.play (Clip.read_raw ev) u e Refine.directs permits BlockWing.Span.enough Refine.direct
  obtain ⟨u,v,Z,hz,⟨z⟩⟩ := Fiber.simulation b ht Twine.Pins.usable
  exact Wisp.sharp (Halves.attempt z) hz (by linarith only [q])

theorem obstruction (h : ¬ Phase3Gap.Point.Witness (tiny r)) : Refutes scheme (r+42) := by
  intro d k T X Q ht ev
  have n := (tiny_pos (r+42)).le
  apply h (Vein.witness ev n ht ?_)
  have q : 2^42*tiny (r+42) ≤ tiny r := tiny_mul (by omega)
  linarith only [q,n]

theorem original_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) : RectResult smaller (2*r+92) := by
  rw [show 2*r+92 = (r+42)*2+8 by omega]
  exact original_from (obstruction h)

theorem routed_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Tradeoff.SingleRect.Result Tradeoff.SingleWing.game 13 16 (2*r+110) := by
  rw [show 2*r+110 = (r+42+9)*2+8 by omega]
  exact routed_from (obstruction h) (by omega)

theorem nested_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) : Nest.Result Nest.game (2*r+126) := by
  rw [show 2*r+126 = (r+42+19)*2+4 by omega]
  exact Nest.close (by omega) (obstruction h)

#print axioms witness
#print axioms obstruction
#print axioms original_of
#print axioms routed_of
#print axioms nested_of
end MIPStar.Connes.Phase3Wing.Vein

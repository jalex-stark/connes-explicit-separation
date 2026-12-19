import Connes.Phase3Wing.Halves
import Connes.Phase3Wing.FiberReturn
import Connes.Phase3Wing.LaceShort
import Connes.Phase3Wing.LaceBound
import Connes.Phase3Wing.VeinCenter

/-! The unpaired Twine game has a supplied projection for every bit.
All stages therefore use the same low-cost registers. -/
namespace MIPStar.Connes.Phase3Wing.Lace.Short
open Matrix AltPort Square Trit Clip Cross Crown Twine.Short
variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 61 k} {X : Fin 99 → Square.Obs d}
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

theorem recoverPoint (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (ht : size T = 1) (q : 1516000000000*δ ≤ tiny r) : Phase3Gap.Point.Witness (tiny r) := by
  have raw := Clip.read_raw ev
  have cp (y : Fin 61) : Copy T (yes (Q y)) (5/12*δ) :=
    Vein.mirror n raw (List.all_eq_true.mp Twine.Short.supplied y (by simp))
  unfold Copy at cp
  choose A p u using cp
  let g : Registers T Q (5/12*δ) := ⟨by positivity,A,p,u⟩
  have v := Vein.of_raw g (s:=scheme) (X:=X) (by rwa [show 12/5*(5/12*δ)=δ by ring])
  obtain ⟨t,b⟩ := Lace.play v (finish g v) early Twine.Short.permits Twine.Short.enough direct
  obtain ⟨u,v,Z,hz,⟨z⟩⟩ := Fiber.simulation b ht Twine.Pins.usable
  exact Wisp.sharp (Halves.attempt z) hz (by linarith only [q,n])

theorem point_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result Twine.Short.game 99 266 965 (2*r+89) :=
  Lace.close (s:=scheme) exact_size commuting (Lace.sound (C:=1516000000000)
    (by norm_num) (by rw [count]; norm_num) recoverPoint h)

#print axioms recoverPoint
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Lace.Short

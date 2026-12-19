import Connes.Phase3Wing.Halves
import Connes.Phase3Wing.FiberReturn
import Connes.Phase3Wing.LaceResolve
import Connes.Phase3Wing.LaceBound

/-! Recover the two-stage Taper game on a rectangular state and
charge only its 263 tested pairs. -/
namespace MIPStar.Connes.Phase3Wing.Lace.Line
open Matrix AltPort Square Trit Clip Cross Crown Taper.Line
variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 61 k} {X : Fin 98 → Square.Obs d}
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

theorem recoverPoint (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (ht : size T = 1) (q : 4291000000000*δ ≤ tiny r) : Phase3Gap.Point.Witness (tiny r) := by
  obtain ⟨m,⟨v⟩⟩ := Line.data ev n
  let g : Registers T Q (84000*δ) := ⟨by positivity,v.mat,v.proj,
    fun i => (v.copy i).mono (by linarith only [n])⟩
  have u := Cross.of_raw g (Clip.read_raw (ev.mono (by linarith only [n])))
  obtain ⟨t,b⟩ := Vein.play (Clip.read_raw ev) u (finish ev n g m v) early Taper.Line.permits
    Taper.Line.enough direct
  obtain ⟨u,v,Z,hz,⟨z⟩⟩ := Fiber.simulation b ht Twine.Pins.usable
  exact Wisp.sharp (Halves.attempt z) hz (by linarith only [q,n])

theorem point_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Result Taper.Line.game 98 263 954 (2*r+92) :=
  Lace.close (s:=scheme) exact_size commuting (Lace.sound (C:=4291000000000)
    (by norm_num) (by rw [count]; norm_num) recoverPoint h)

#print axioms recoverPoint
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Lace.Line

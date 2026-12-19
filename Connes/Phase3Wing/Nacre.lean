import Connes.Phase3Wing.Harp
import Connes.Phase3Wing.NacrePerfect
import Connes.Phase3Wing.NacreResolve

/-! Reverse one gate's activation and omit a binary calibration.
Reconstruct it using the two observations with opposite activations. -/
namespace MIPStar.Connes.Phase3Wing.Nacre
open Matrix AltPort Square Trit Clip Cross Crown
set_option maxHeartbeats 4800000
set_option maxRecDepth 65536

private theorem apart : Twine.Tally.separate scheme = true := by decide
private theorem live_pairs : (Clip.rules scheme).all Rule.relevant = true := by decide
private theorem won : ((Clip.rules scheme).map Twine.Tally.counts).sum = 943 := by decide

theorem exact_size : game.weights.length = 260 ∧ game.wins.length = 943 := by
  have h := Twine.Tally.tally apart live_pairs
  exact ⟨h.1.trans count,h.2.trans won⟩

theorem unit_weights : ∀ v ∈ game.weights, v.2.2 = 1 := Lace.unit_weights scheme

variable {r d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 97 → Square.Obs d}

theorem recoverPoint (ev : Actual scheme T X Q δ) (n : 0 ≤ δ)
    (ht : size T = 1) (q : 4291000000000*δ ≤ tiny r) : Phase3Gap.Point.Witness (tiny r) := by
  obtain ⟨m,⟨v⟩⟩ := Nacre.data ev n
  let g : Registers T Q (84000*δ) := ⟨by positivity,v.mat,v.proj,
    fun i => (v.copy i).mono (by linarith only [n])⟩
  have u := Cross.of_raw g (Clip.read_raw (ev.mono (by linarith only [n])))
  obtain ⟨t,b⟩ := Vein.play (Clip.read_raw ev) u (finish ev n g m v) early Nacre.permits
    Nacre.enough Nacre.direct
  obtain ⟨u,v,Z,hz,⟨z⟩⟩ := Fiber.simulation b ht Harp.usable
  exact Harp.sharp (Halves.attempt z) hz (by linarith only [q,n])

theorem point_of (h : ¬ Phase3Gap.Point.Witness (tiny r)) :
    Harp.Result game 97 60 260 943 (2*r+92) :=
  Harp.close (s:=scheme) exact_size commuting (Lace.sound (C:=4291000000000)
    (by norm_num) (by rw [count]; norm_num) recoverPoint h)

#print axioms exact_size
#print axioms unit_weights
#print axioms recoverPoint
#print axioms point_of
end MIPStar.Connes.Phase3Wing.Nacre

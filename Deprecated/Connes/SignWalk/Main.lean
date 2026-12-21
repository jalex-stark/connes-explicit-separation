import Connes.SignWalk.Main
import Deprecated.Connes.Inset.Estimate
import Deprecated.Connes.Accel.Sharp
import Deprecated.Connes.SixGate

/-! Declarations formerly in `Connes.SignWalk.Main` that no main theorem uses. -/

/-!
# The marked tests with arbitrary auxiliary smoothing error

The original tuple takes a paired channel. After padding only the
two ordinary readiness witnesses at the stated tolerance are needed.
-/
namespace MIPStar.Connes.SignWalk
open ShortWalk (power reach moment Tested second_moment)

open Crown AltPort ConnesSeven Weighted
open LowWalk (six base)
open Terminal (Profile Regular Provides)
variable {precision : ℕ}
open Relax (size pad)
noncomputable section

variable {d : ℕ} [NeZero d] {δ η β : ℝ} {p : Profile} {a L : ℝ} {r : ℕ}

theorem four (f : Provides p r) (hp : Budget precision p a) {B : Base d} (g : B.Inputs δ)
    (q : Thermal.Paired B.H (tiny r)) (s : Thermal.Paired B.G (tiny r))
    (h : Thermal.Ready (Relax.Four.padded B).H β)
    (k : Thermal.Ready (Relax.Four.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : δ ≤ tiny 15) :
    Near (1/2) B.g B.l := by
  obtain ⟨A,u⟩ := f B.H q
  obtain ⟨D,v⟩ := f B.G s
  rw [← Relax.Four.pad_H] at u
  rw [← Relax.Four.pad_G] at v
  have j := Relax.Four.inputs g
  have w := base j hd h k
  have t : Near (49/100) (Relax.Four.padded B).g (Relax.Four.padded B).l :=
    marked hp hs w.nonneg w u v (Relax.Four.padded B).z j.cube hz 3 6
  rw [(Relax.Four.pad_mark B).1,(Relax.Four.pad_mark B).2] at t
  exact Relax.unpad t

end
end MIPStar.Connes.SignWalk

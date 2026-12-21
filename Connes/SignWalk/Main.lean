import Connes.SignWalk.Return
import Connes.Orbit.Anticommuting
import Connes.SixThermal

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

theorem close (f : Provides p r) (hp : Budget precision p a L) {B : Six d} (g : B.Unsigned δ η)
    (q : Thermal.Paired B.H (tiny r)) (s : Thermal.Paired B.G (tiny r))
    (h : Thermal.Ready (Relax.Independent.padded B).H β)
    (k : Thermal.Ready (Relax.Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : η ≤ tiny 15) :
    Near L (pad d B.g) (pad d B.l) := by
  obtain ⟨A,u⟩ := f B.H q
  obtain ⟨D,v⟩ := f B.G s
  rw [← Relax.Independent.pad_H] at u
  rw [← Relax.Independent.pad_G] at v
  have j := Relax.Independent.pad_unsigned g
  have w := six j.toStrong hd h k
  have t : Near L (Relax.Independent.padded B).g (Relax.Independent.padded B).l :=
    marked hp hs w.nonneg w u v (Relax.Independent.padded B).z (SixReturn.central j) hz 3 6
  rwa [(Relax.Independent.pad_mark B).1,(Relax.Independent.pad_mark B).2] at t

theorem impossible (f : Provides p r) (hp : Budget precision p a (7/5)) {B : Six d} (g : B.Inputs δ η)
    (q : Thermal.Paired B.H (tiny r)) (s : Thermal.Paired B.G (tiny r))
    (h : Thermal.Ready (Relax.Independent.padded B).H β)
    (k : Thermal.Ready (Relax.Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : η ≤ tiny 15) : False :=
  Orbit.far g.bad hz (Orbit.unpad (close f hp g.toUnsigned q s h k hd hs hz))

end
end MIPStar.Connes.SignWalk

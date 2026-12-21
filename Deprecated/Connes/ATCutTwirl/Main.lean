import Connes.ATCutTwirl.Main
import Deprecated.Connes.ATCutPad.Main

/-! Declarations formerly in `Connes.ATCutTwirl.Main` that no main theorem uses. -/

/-!
# The marked tests with arbitrary auxiliary smoothing error

The original tuple takes a paired channel. After padding only the
two ordinary readiness witnesses at the stated tolerance are needed.
-/
namespace MIPStar.Connes.ATCutTwirl
open ShortWalk (power reach moment Tested second_moment)

open Crown AltPort ConnesSeven Weighted
open LowWalk (six base)
open Terminal (Profile Regular)
open ATCutPad
variable {precision : ℕ}
noncomputable section

variable {d : ℕ} [NeZero d] {δ η β : ℝ} {p : Profile} {a L : ℝ} {r : ℕ}

theorem four (f : Provides p r) (hp : Budget precision p a) {B : Base d} (g : B.Inputs δ)
    (q : Heat.Paired B.H (tiny r)) (s : Heat.Paired B.G (tiny r))
    (h : Thermal.Ready (Four.padded B).H β)
    (k : Thermal.Ready (Four.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : δ ≤ tiny 15) :
    Near (1/2) B.g B.l := by
  obtain ⟨A,u⟩ := f B.H q
  obtain ⟨D,v⟩ := f B.G s
  rw [← Four.pad_H] at u
  rw [← Four.pad_G] at v
  have j := Four.inputs g
  have w := base j hd h k
  have t : Near (49/100) (Four.padded B).g (Four.padded B).l :=
    marked hp hs w.nonneg w u v (Four.padded B).z j.cube hz 3 6
  rw [(Four.pad_mark B).1,(Four.pad_mark B).2] at t
  exact unpad t

end
end MIPStar.Connes.ATCutTwirl

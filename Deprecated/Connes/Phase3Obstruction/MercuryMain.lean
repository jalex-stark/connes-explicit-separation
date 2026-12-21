import Connes.Phase3Obstruction.MercuryMain
import Deprecated.Connes.Phase3Obstruction.MercurySmooth

/-! Declarations formerly in `Connes.Phase3Obstruction.MercuryMain` that no main theorem uses. -/

/-!
The additional preliminary cycle is required only on the common
identity extension in TwinMain.
-/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open ShortWalk (power reach Tested)

open Crown AltPort ConnesSeven Weighted
open LowWalk (six base)
open Terminal (Profile Regular)
open ATCutPad
variable {precision : ℕ}
noncomputable section

variable {d : ℕ} [NeZero d] {δ η β : ℝ} {p₀ p : Profile} {a L : ℝ} {r₀ r : ℕ}

theorem four (f₀ : Provides p₀ r₀) (f : Provides p r) (hp : Budget precision 20 p₀ p a (49/100)) {B : Base d} (g : B.Inputs δ)
    (q : Heat.Paired B.H (tiny r₀)) (s : Heat.Paired B.G (tiny r))
    (h : Thermal.Ready (Four.padded B).H β)
    (k : Thermal.Ready (Four.padded B).G β) (warm : Prepared (Four.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : δ ≤ tiny 20) :
    Near (1/2) B.g B.l := by
  obtain ⟨A,u⟩ := f₀ B.H q
  obtain ⟨D,v⟩ := f B.G s
  rw [← Four.pad_H] at u
  rw [← Four.pad_G] at v
  have j := Four.inputs g
  have w := base j hd h k
  have t : Near (49/100) (Four.padded B).g (Four.padded B).l :=
    marked hp hs w.nonneg w warm u v (Four.padded B).z j.cube hz 3 6
  rw [(Four.pad_mark B).1,(Four.pad_mark B).2] at t
  exact unpad t

end
end MIPStar.Connes.Phase3Obstruction.Mercury

module

/- Adapt HotClip.Main to the enlarged common pad. -/
public import Connes.ATCutPad.Shift
public import Connes.HeatPair
public import Connes.SignWalk.Return
public import Connes.Orbit.Anticommuting
public import Connes.SixThermal

@[expose] public section
/-!
# The marked tests with arbitrary auxiliary smoothing error

The original tuple takes a paired channel. After padding only the
two ordinary readiness witnesses at the stated tolerance are needed.
-/
namespace MIPStar.Connes.ATCutPad
open ShortWalk (power reach moment Tested second_moment)

open Crown ThomGame.Analysis ConnesSeven Weighted
open LowWalk (six base)
open Terminal (Profile Regular)
open SignWalk (Budget marked)
variable {precision : ℕ}
noncomputable section

def Provides (p : Profile) (r : ℕ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Heat.Paired U (tiny r) → ∃ A, Regular p (fun i => pad d (U i)) A

variable {d : ℕ} [NeZero d] {δ η β : ℝ} {p : Profile} {a L : ℝ} {r : ℕ}

theorem close (f : Provides p r) (hp : Budget precision p a L) {B : Six d} (g : B.Unsigned δ η)
    (q : Heat.Paired B.H (tiny r)) (s : Heat.Paired B.G (tiny r))
    (h : Thermal.Ready (Independent.padded B).H β)
    (k : Thermal.Ready (Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : η ≤ tiny 15) :
    Near L (pad d B.g) (pad d B.l) := by
  obtain ⟨A,u⟩ := f B.H q
  obtain ⟨D,v⟩ := f B.G s
  rw [← Independent.pad_H] at u
  rw [← Independent.pad_G] at v
  have j := Independent.pad_unsigned g
  have w := six j.toStrong hd h k
  have t : Near L (Independent.padded B).g (Independent.padded B).l :=
    marked hp hs w.nonneg w u v (Independent.padded B).z (SixReturn.central j) hz 3 6
  rwa [(Independent.pad_mark B).1,(Independent.pad_mark B).2] at t

theorem impossible (f : Provides p r) (hp : Budget precision p a (7/5)) {B : Six d} (g : B.Inputs δ η)
    (q : Heat.Paired B.H (tiny r)) (s : Heat.Paired B.G (tiny r))
    (h : Thermal.Ready (Independent.padded B).H β)
    (k : Thermal.Ready (Independent.padded B).G β)
    (hd : 128*δ ≤ β) (hs : β ≤ tiny (8+power precision)*p.energy) (hz : η ≤ tiny 15) : False :=
  Orbit.far g.bad hz (unpad_six (close f hp g.toUnsigned q s h k hd hs hz))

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
end MIPStar.Connes.ATCutPad

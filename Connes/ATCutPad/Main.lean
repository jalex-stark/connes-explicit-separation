/- Adapt HotClip.Main to the enlarged common pad. -/
import Connes.ATCutPad.Shift
import Connes.HeatPair
import Connes.SignWalk.Return
import Connes.Orbit.Anticommuting
import Connes.SixThermal

/-!
# The marked tests with arbitrary auxiliary smoothing error

The original tuple takes a paired channel. After padding only the
two ordinary readiness witnesses at the stated tolerance are needed.
-/
namespace MIPStar.Connes.ATCutPad
open ShortWalk (power reach moment Tested second_moment)

open Crown AltPort ConnesSeven Weighted
open LowWalk (six base)
open Terminal (Profile Regular)
open SignWalk (Budget marked)
variable {precision : ℕ}
noncomputable section

def Provides (p : Profile) (r : ℕ) : Prop :=
  ∀ {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d),
    Heat.Paired U (tiny r) → ∃ A, Regular p (fun i => pad d (U i)) A

variable {d : ℕ} [NeZero d] {δ η β : ℝ} {p : Profile} {a L : ℝ} {r : ℕ}

end
end MIPStar.Connes.ATCutPad

import Connes.HeatApply
import Connes.ShortWalk.Moment
import Connes.Orbit.Anticommuting
import Connes.SixThermal
import Connes.Accel.Ledger
import Connes.Accel.SumPath
import Connes.Accel.Controls
import Connes.CascadeIterate
import Connes.FiveSharp.Five
import Connes.ShearSharp.Final
import Connes.CascadeRun
import Connes.Weighted.Advance
import Connes.Accel.Sharp
import Connes.Weighted.Weight
import Connes.Weighted.Phase
import Connes.Accel.Fee

/-! HEAT §6. Feed the paired estimates to the two matching arguments. -/
namespace MIPStar.Connes.Heat
open Terminal (Profile Provides)
open AltPort Crown
open ShortWalk (power)
variable {precision : ℕ} {a : ℝ} {p : Profile} {r : ℕ}

theorem push (r : ℕ) : 128*tiny (r+50) ≤ tiny r := by
  rw [show (128:ℝ) = 2^7 by norm_num]
  exact tiny_mul (by omega)

end MIPStar.Connes.Heat

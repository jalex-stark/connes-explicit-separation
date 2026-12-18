module

public import Connes.HeatApply
public import Connes.ShortWalk.Moment
public import Connes.Orbit.Anticommuting
public import Connes.SixThermal
public import Connes.Accel.Ledger
public import Connes.Accel.SumPath
public import Connes.Accel.Controls
public import Connes.CascadeIterate
public import Connes.FiveSharp.Five
public import Connes.ShearSharp.Final
public import Connes.CascadeRun
public import Connes.Weighted.Advance
public import Connes.Accel.Sharp
public import Connes.Weighted.Weight
public import Connes.Weighted.Phase
public import Connes.Accel.Fee

@[expose] public section
/-! HEAT §6. Feed the paired estimates to the two matching arguments. -/
namespace MIPStar.Connes.Heat
open Terminal (Profile Provides)
open ThomGame.Analysis Crown
open ShortWalk (power)
variable {precision : ℕ} {a : ℝ} {p : Profile} {r : ℕ}

theorem push (r : ℕ) : 128*tiny (r+50) ≤ tiny r := by
  rw [show (128:ℝ) = 2^7 by norm_num]
  exact tiny_mul (by omega)

end MIPStar.Connes.Heat

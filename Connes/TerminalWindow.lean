import Connes.Refine.Recover
import Connes.GyzInterface
import Connes.TerminalProfile

/-! TERMINAL §6. Scalar hypotheses for the two channel powers.
The budget for the tests is independent of the number of summands. -/
namespace MIPStar.Connes.Terminal

open AltPort Crown
noncomputable section

structure Window where
  gapBits : ℕ
  rhoBits : ℕ
  buffer : ℝ
  root : ℝ
  mass : ℝ
  radius : ℝ
  axis : ℝ
  mixed : ℝ

namespace Window
variable (w : Window)

def gap := tiny w.gapBits
def rho := tiny w.rhoBits
def delta := w.rho / 128
def steps := 2^(w.gapBits+9)
def total := w.steps * 2^7

theorem steps_cast : (w.steps : ℝ) = 2^(w.gapBits+9) := by
  simp only [steps,Nat.cast_pow,Nat.cast_ofNat]

theorem steps_even : Even w.steps := by
  refine ⟨2^(w.gapBits+8),?_⟩
  rw [steps,show w.gapBits+9 = w.gapBits+8+1 by omega,pow_succ,mul_two]

theorem gap_pos : 0 < w.gap := tiny_pos _
theorem rho_pos : 0 < w.rho := tiny_pos _

structure Valid : Prop where
  long : 29 ≤ w.gapBits
  narrow : 10 ≤ w.rhoBits
  wide : w.rhoBits ≤ 128
  root : 0 ≤ w.root
  mass : 2*(4096*w.buffer^2 + 2048*w.steps*w.root^2/w.delta) ≤ w.mass
  radius : 0 ≤ w.radius
  radius_sq : w.rho ≤ w.radius^2
  axis : 0 ≤ w.axis
  axis_sq : 2*w.mass ≤ w.axis^2
  axis_more : w.mass + 2*w.rho ≤ w.axis^2
  mixed : 113*w.radius + 2*w.axis ≤ w.mixed

variable {w} (hw : w.Valid)
include hw

end Window

end
end MIPStar.Connes.Terminal

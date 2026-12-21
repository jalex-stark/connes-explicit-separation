import Connes.Phase3Small.RelayCode
import Connes.Phase3Small.CoastRates
import Connes.Phase3Small.TidePins

/-! Charge the actual costs of the reading and transport, rounded only
once after taking account of the question distribution. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Crown Weft
open Double (Readout Roles Test Plan)
open Mask (played Strong)
open Mux (Meter)
noncomputable section
variable {d k r b n m l t N M : ℕ} {T : Rect d k} {w : Mask} {C a : ℝ}
    {o : Weft.Play l t} {c : Board n m} {s : Relay l t}

/-- Definitionally the reader hypothesis in Phase3Weft.Exact. -/
def Reading (c : Board n m) (C : ℝ) : Prop :=
  ∀ {D K r : ℕ} {Y : Rect D K} {η : ℝ}, Attempt c Y η → size Y = 1 →
    C*η ≤ tiny r → Witness (tiny r)

def amp (r : ℕ) (a C : ℝ) := tiny r/(a*C)

theorem positive (r : ℕ) (hc : 858000 ≤ a*C) : 0 ≤ amp r a C :=
  div_nonneg (tiny_pos _).le (by linarith)

theorem enough (r : ℕ) (hc : 858000 ≤ a*C) (hb : 9*(a*C)^2 ≤ (2:ℝ)^b) :
    9 * tiny (2*r+b) ≤ (amp r a C)^2 := by
  have p : 0 < a*C := by linarith
  unfold amp
  rw [div_pow,le_div_iff₀ (by positivity),tiny_pow,Nat.mul_comm r 2]
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hb (tiny_pos _).le).trans (tiny_shift _ _).le

theorem scale (r : ℕ) (hc : 858000 ≤ a*C) : C*(a*amp r a C) = tiny r := by
  have p : a*C ≠ 0 := by linarith
  rw [← mul_assoc,mul_comm C,amp,mul_div_cancel₀ _ p]

variable [NeZero N] [NeZero M]

end
end MIPStar.Connes.Phase3Small.Tide

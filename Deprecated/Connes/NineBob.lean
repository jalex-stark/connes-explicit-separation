import Connes.NineBob
import Deprecated.Connes.NineReturn

/-! Declarations formerly in `Connes.NineBob` that no main theorem uses. -/

/-! NINE §2. A Bob unitary for every high-bit-zero outcome.
The common scalar is 1 + i to avoid introducing square roots. -/
namespace MIPStar.Connes.Nine
open Square Matrix AltPort
open Win (sign)
noncomputable section

theorem factor_pos : 1 ≤ ‖factor‖ := by
  simpa [factor] using Complex.abs_re_le_norm factor

variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

end
end MIPStar.Connes.Nine

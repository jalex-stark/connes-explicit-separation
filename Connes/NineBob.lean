module

public import Connes.NineReturn

@[expose] public section
/-! NINE §2. A Bob unitary for every high-bit-zero outcome.
The common scalar is 1 + i to avoid introducing square roots. -/
namespace MIPStar.Connes.Nine
open Square Matrix ThomGame.Analysis
open Win (sign)
noncomputable section

def factor := 1 + Complex.I

theorem modulus : factor * star factor = 2 := by
  apply Complex.ext <;> norm_num [factor]

theorem factor_norm : ‖factor‖ ≤ 2 := by
  apply (norm_add_le (1:ℂ) Complex.I).trans
  norm_num

theorem factor_pos : 1 ≤ ‖factor‖ := by
  simpa [factor] using Complex.abs_re_le_norm factor

variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

end
end MIPStar.Connes.Nine

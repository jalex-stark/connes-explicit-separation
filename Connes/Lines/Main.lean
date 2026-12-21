import Connes.Lines.Test
import Connes.Lines.Pool
import Connes.GyzInterface
import Connes.Lines.Powers

/-! FINITE2.md §6. Return to the original trace denominator. -/
namespace MIPStar.Connes.Lines

open AltPort Crown
noncomputable section

theorem ratio {d m : ℕ} [NeZero d] (hm : m ≤ 3*d) :
    Real.sqrt ((m:ℝ)/d) ≤ 2 := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have ht : (m:ℝ) ≤ 3*d := by exact_mod_cast hm
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hd).mpr (by linarith only [ht,hd])⟩

end
end MIPStar.Connes.Lines

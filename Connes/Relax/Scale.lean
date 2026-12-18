module

public import Connes.Relax.Pad

@[expose] public section
/-! Move.Scale applied to the new recovery error and spare dimension. -/
namespace MIPStar.Connes.Relax

open Matrix ThomGame.Analysis
noncomputable section

variable {d h m n : ℕ} [NeZero d]

theorem ratio_le (d : ℕ) [NeZero d] : (d : ℝ) / size d ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (NeZero.pos (size d)) : 0 < (size d : ℝ))).mpr
  exact_mod_cast (Nat.le_add_right d (extra d))

theorem scale_le (d : ℕ) [NeZero d] : Real.sqrt ((d : ℝ) / size d) ≤ 1 :=
  (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa only [one_pow] using ratio_le d⟩)

theorem shrink_energy (U : Fin h → UnitaryMatrix m) (V : Fin h → UnitaryMatrix n)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    matrixIntertwiningEnergy (size d) U V X ≤ matrixIntertwiningEnergy d U V X := by
  rw [Move.scale_energy (d := d) (size d)]
  exact mul_le_of_le_one_left (matrixIntertwiningEnergy_nonneg _ _ _ _) (ratio_le _)

theorem shrink_trace {X : CMatrix n} (hx : 0 ≤ matrixTraceReal d X) :
    matrixTraceReal (size d) X ≤ matrixTraceReal d X := by
  rw [Move.scale_trace (d := d) (size d)]
  exact mul_le_of_le_one_left hx (ratio_le _)

end
end MIPStar.Connes.Relax

module

public import Connes.Ease.Pad

@[expose] public section
/-! Move.Scale applied to the new recovery error and spare dimension. -/
namespace MIPStar.Connes.Ease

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

/-- Dividing by the new dimension preserves both inequalities, including the
coefficient of the square root in the first one. -/
theorem recover_scale {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} (H : Refine.Recovered (h := h) d W D) :
    Refine.Recovered (h := h) (size d) W D := by
  constructor
  · intro X hx
    obtain ⟨Z,hz,hzn,hq⟩ := H.distance X hx
    refine ⟨Z,hz,hzn,?_⟩
    rw [Move.scale_norm (d := d) (size d), Move.scale_energy (d := d) (size d),
      Real.sqrt_mul (by positivity)]
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_left_comm _ (1024 : ℝ)]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (scale_le d))
  · intro X hx hn
    exact (Real.sqrt_le_sqrt (shrink_energy W W X)).trans (H.energy X hx hn)

#print axioms recover_scale

end
end MIPStar.Connes.Ease

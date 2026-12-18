module

public import Connes.ATCutPad.Pad

@[expose] public section
/-! The dimension changes of Relax.Scale, Relax.Locate and Relax.Prepare at the new common rank. -/
namespace MIPStar.Connes.ATCutPad

open Matrix ThomGame.Analysis
noncomputable section

variable {d h m n : ℕ}

theorem ratio_le (d : ℕ) [NeZero d] : (d : ℝ) / size d ≤ 1 := by
  apply (div_le_one (Nat.cast_pos.mpr (NeZero.pos (size d)) : 0 < (size d : ℝ))).mpr
  exact_mod_cast (Nat.le_add_right d (extra d))

theorem scale_le (d : ℕ) [NeZero d] : Real.sqrt ((d : ℝ) / size d) ≤ 1 :=
  (Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa only [one_pow] using ratio_le d⟩)

theorem shrink_energy [NeZero d] (U : Fin h → UnitaryMatrix m) (V : Fin h → UnitaryMatrix n)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    matrixIntertwiningEnergy (size d) U V X ≤ matrixIntertwiningEnergy d U V X := by
  rw [Move.scale_energy (d := d) (size d)]
  exact mul_le_of_le_one_left (matrixIntertwiningEnergy_nonneg _ _ _ _) (ratio_le _)

theorem shrink_trace [NeZero d] {X : CMatrix n} (hx : 0 ≤ matrixTraceReal d X) :
    matrixTraceReal (size d) X ≤ matrixTraceReal d X := by
  rw [Move.scale_trace (d := d) (size d)]
  exact mul_le_of_le_one_left hx (ratio_le _)

theorem fit [NeZero d] {e : CMatrix m} (he : IsStarProjection e)
    (h : matrixTraceReal d e ≤ 1+(1/2)^28) : e.rank ≤ size d := by
  rw [matrixTraceReal_projection_rank d he] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh := (div_le_iff₀ hd).mp h
  unfold size extra
  by_cases h0 : e.rank ≤ d
  · exact h0.trans (Nat.le_add_right ..)
  have hl : (e.rank-d)*2^28 ≤ d := by
    have hge : d ≤ e.rank := le_of_not_ge h0
    have ht : (((e.rank - d) * 2^28 : ℕ) : ℝ) ≤ (d:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub hge,Nat.cast_pow,Nat.cast_ofNat]
      linarith only [hh,hd]
    exact_mod_cast ht
  have hs := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^28)).mpr hl
  omega

theorem trace_pad (d : ℕ) [NeZero d] :
    matrixTraceReal d (1 : CMatrix (size d)) ≤ 1 + (1/2)^28 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have he : (extra d : ℝ) * 2^28 ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d (2^28)
  have trace_id (n : ℕ) : matrixTraceReal d (1 : CMatrix n) = (n : ℝ) / d := by
    simp [matrixTraceReal]
  rw [trace_id, size, Nat.cast_add]
  apply (div_le_iff₀ hd).mpr
  linarith only [he]

theorem widen_range (Y : Matrix (Fin m) (Fin d) ℂ) :
    (Y * (inclusion d)ᴴ) * (Y * (inclusion d)ᴴ)ᴴ = Y * Yᴴ := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Y,
    inclusion_iso,Matrix.mul_one]

theorem widen_pi {Y : Matrix (Fin m) (Fin d) ℂ} (hy : IsStarProjection (Yᴴ * Y)) :
    IsStarProjection ((Y * (inclusion d)ᴴ)ᴴ * (Y * (inclusion d)ᴴ)) := by
  let V := Y * (inclusion d)ᴴ
  have h0 : IsStarProjection (Vᴴᴴ * Vᴴ) := by
    rw [conjTranspose_conjTranspose,widen_range]
    exact matrixPartialIsometry_final_projection hy
  simpa only [conjTranspose_conjTranspose] using matrixPartialIsometry_final_projection h0

theorem widen_energy (r : ℕ) (U : Fin h → UnitaryMatrix d) (W : Fin h → UnitaryMatrix m)
    (Y : Matrix (Fin m) (Fin d) ℂ) :
    matrixIntertwiningEnergy r (fun i => pad d (U i)) W (Y * (inclusion d)ᴴ) =
    matrixIntertwiningEnergy r U W Y := by
  unfold matrixIntertwiningEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc Y _,pad_left,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.sub_mul,
    rectHSNorm_mul_frame_adjoint _ (inclusion_iso _)]

theorem pad_append (U : Fin h → UnitaryMatrix d) :
    Fin.append (fun i => pad d (U i)) (fun i => pad d (U i)) =
    fun j => pad d (Fin.append U U j) := by
  refine funext (Fin.addCases (fun _ => ?_) fun _ => ?_) <;>
    simp only [Fin.append_left,Fin.append_right]

end
end MIPStar.Connes.ATCutPad

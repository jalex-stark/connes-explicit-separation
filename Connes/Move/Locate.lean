module

public import Connes.Move.Energy
public import Connes.Move.Round
public import Connes.Move.Complete

@[expose] public section
/-! FINITE2.md §7. The spare dimension absorbs the rank excess even after
integer rounding. We use the same spare space for all recovered algebras. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m d h : ℕ}

theorem fit [NeZero d] {e : CMatrix m} (he : IsStarProjection e)
    (h : matrixTraceReal d e ≤ 1+(1/2)^226) : e.rank ≤ size d := by
  rw [matrixTraceReal_projection_rank d he] at h
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hh := (div_le_iff₀ hd).mp h
  unfold size extra
  by_cases h0 : e.rank ≤ d
  · exact h0.trans (Nat.le_add_right ..)
  have hl : (e.rank-d)*2^120 ≤ d := by
    have hge : d ≤ e.rank := le_of_not_ge h0
    have ht : (((e.rank - d) * 2^120 : ℕ) : ℝ) ≤ (d:ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub hge,Nat.cast_pow,Nat.cast_ofNat]
      linarith only [hh,hd]
    exact_mod_cast ht
  have hs := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^120)).mpr hl
  omega

theorem trace_one (d : ℕ) [NeZero d] : matrixTraceReal d (1 : CMatrix d) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp [matrixTraceReal,hd]

theorem trace_pad (d : ℕ) [NeZero d] :
    matrixTraceReal d (1 : CMatrix (size d)) ≤ 1 + (1/2)^120 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have he : (extra d : ℝ) * 2^120 ≤ (d : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self d (2^120)
  have trace_id (n : ℕ) : matrixTraceReal d (1 : CMatrix n) = (n : ℝ) / d := by
    simp [matrixTraceReal]
  rw [trace_id, size, Nat.cast_add]
  apply (div_le_iff₀ hd).mpr
  linarith only [he]

/-- Apply recovery on the approximate range projection, then take a spectral cut. -/
theorem Recovered.locate [NeZero m] {U : Fin (h+h) → UnitaryMatrix d}
    {W : Fin (h+h) → UnitaryMatrix m} {D : StarSubalgebra ℂ (CMatrix m)}
    (hD : Recovered (h := h) d W D) {Y : Matrix (Fin m) (Fin d) ℂ}
    (hy : IsStarProjection (Yᴴ * Y)) (hi : matrixIntertwiningEnergy d U W Y ≤ (1/2)^344) :
    ∃ e ∈ D, IsStarProjection e ∧ rectHSNorm d (Y*Yᴴ-e)^2 ≤ (1/2)^226 ∧
      |matrixTraceReal d e - matrixTraceReal d (Y*Yᴴ)| ≤ (1/2)^226 := by
  have h := energy_range d U W (small_pi hy)
  have hE : Real.sqrt (matrixIntertwiningEnergy d W W (Y * Yᴴ)) ≤ (1/2)^171 :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,
      h.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans (by
        rw [show 344 = 172*2 from rfl,pow_mul]
        norm_num))⟩
  obtain ⟨A,ha,_,haq⟩ := hD.distance _ ((small_pi hy).mul (small_pi hy).adj).op
  have hA : rectHSNorm d (Y*Yᴴ-A) ≤ (1/2)^115 := by linarith only [hE,haq]
  have hab := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) hA 2
  obtain ⟨e,he,hep,hq,ht⟩ := round D d (matrixPartialIsometry_final_projection hy) ha
  exact ⟨e,he,hep,hq.trans (by linarith only [hab]),ht.trans (by linarith only [hab])⟩

#print axioms fit
#print axioms Recovered.locate

end
end MIPStar.Connes.Move

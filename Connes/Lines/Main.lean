module

public import Connes.Lines.Algebra
public import Connes.Lines.Tests

@[expose] public section
/-! FINITE2.md §6. Return to the original trace denominator. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
noncomputable section

theorem ratio {d m : ℕ} [NeZero d] (hm : m ≤ 3*d) :
    Real.sqrt ((m:ℝ)/d) ≤ 2 := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have ht : (m:ℝ) ≤ 3*d := by exact_mod_cast hm
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hd).mpr (by linarith only [ht,hd])⟩

/-- FINITE2.md (20), derived from the scalar gap on each nonzero projection,
the dimension bound, and the contraction-wise estimate (16). -/
theorem reconstruct {d m h : ℕ} [NeZero d] [NeZero m] [NeZero h]
    (W : Fin (h+h) → UnitaryMatrix m) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70))
    (hne : ∀ i, P.E i ≠ 0) (hm : m ≤ 3*d) (hs : Twins.NormalSmooth W) :
    ∃ D, Move.Recovered (h := h) d W D := by
  obtain ⟨D,hD⟩ := approximate P hne hs
  refine ⟨D,?_,?_⟩
  · intro X hx
    obtain ⟨Z,hz,hzn,hq⟩ := distance hs hD X hx
    refine ⟨Z,hz,hzn,?_⟩
    rw [Move.scale_norm (d := m) d,rectHSNorm_eq_hsNorm,Move.scale_energy (d := m) d,
      matrixIntertwiningEnergy_eq_coordinate,Real.sqrt_mul (by positivity)]
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_left_comm _ (1024:ℝ)]
    exact add_le_add le_rfl (by linarith only [ratio hm])
  · intro X hd hx
    rw [Move.scale_energy (d := m) d,matrixIntertwiningEnergy_eq_coordinate,
      Real.sqrt_mul (by positivity)]
    exact (mul_le_mul (ratio hm) (energy hD X hd hx) (Real.sqrt_nonneg _) (by norm_num)).trans
      (by norm_num)

theorem result : Statement := fun W P hne hm hs => reconstruct W P hne hm hs

#print axioms reconstruct
#print axioms result

end
end MIPStar.Connes.Lines

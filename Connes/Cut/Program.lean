module

public import Connes.Cut.Round

@[expose] public section
/-! SQUARES §4 for the explicit crown program. This is a finite-dimensional
result. No assumption on the rank or singular values of T is used. -/

namespace MIPStar.Connes.Cut

open Crown ThomGame.Analysis Matrix

variable {d k : ℕ}

/-- The weighted version, with no upper bound on the intertwining tolerance. -/
theorem common_corner_nonneg (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k)
    {θ : ℝ} (hθ : 0 ≤ θ) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Fin 27 → UnitaryMatrix n, Program (24 * Real.sqrt θ) U := by
  by_cases hs : θ ≤ 1/144
  · obtain ⟨P, hne, hP, he⟩ := weighted_cut T u v (residual u) hθ hs hT h hw
    exact ⟨P.rank, rank_ne_zero hP hne, round_program hθ hP hne u he⟩
  · have ht : 2 ≤ 24 * Real.sqrt θ := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hθ]
      linarith only [lt_of_not_ge hs]
    refine ⟨1, inferInstance, fun _ => 1, fun i => ?_⟩
    exact (unitaryDist_le_two _ _).trans ht

/-- The positive-tolerance version. -/
theorem common_corner (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k)
    {θ : ℝ} (hθ : 0 < θ) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Fin 27 → UnitaryMatrix n, Program (24 * Real.sqrt θ) U :=
  common_corner_nonneg T u v hθ.le hT h hw

/-- The sharpened common corner in the original hypotheses. -/
theorem program_of_intertwining_sharp (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 < θ) (_hle : θ ≤ 1) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i : Fin 41, rectHSNorm 1 (((Crown.read u (words i)).val -
      (Crown.target (-1 : UnitaryMatrix d) i).val) * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Fin 27 → UnitaryMatrix n, Program (24 * Real.sqrt θ) U :=
  common_corner T u v hθ hT h hw

/-- The constant in SQUARES §4, equation (6). -/
theorem program_of_intertwining_64 (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 < θ) (hle : θ ≤ 1) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i : Fin 41, rectHSNorm 1 (((Crown.read u (words i)).val -
      (Crown.target (-1 : UnitaryMatrix d) i).val) * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Fin 27 → UnitaryMatrix n, Program (64 * Real.sqrt θ) U := by
  obtain ⟨n, hn, U, hp⟩ := program_of_intertwining_sharp T u v hθ hle hT h hw
  exact ⟨n, hn, U, fun i => (hp i).mono
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩

/-- A coarser bound for applications with the original power-of-two budget. -/
theorem program_of_intertwining (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 < θ) (hle : θ ≤ 1) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i : Fin 41, rectHSNorm 1 (((Crown.read u (words i)).val -
      (Crown.target (-1 : UnitaryMatrix d) i).val) * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Fin 27 → UnitaryMatrix n, Program (128 * Real.sqrt θ) U := by
  obtain ⟨n, hn, U, hp⟩ := program_of_intertwining_64 T u v hθ hle hT h hw
  exact ⟨n, hn, U, fun i => (hp i).mono
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩

#print axioms common_corner_nonneg
#print axioms common_corner
#print axioms program_of_intertwining_sharp
#print axioms program_of_intertwining_64
#print axioms program_of_intertwining

end MIPStar.Connes.Cut

module

public import Connes.Refine.Algebra

@[expose] public section
/-! The mixed norm controls tests on both sides, now with separate
distance and energy errors and a power of length 2^86. The argument
uses Lines.form_bounds and the scaling lemmas from Move.Scale. -/

namespace MIPStar.Connes.Refine

open ThomGame.Analysis Crown
open Lines (form_bounds ratio)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)}

omit [NeZero h] in
theorem unit_bound {r : ℝ} {F : CMatrix m →ₗ[ℂ] CMatrix m}
    (hf : matrixMixedNorm (F - matrixTraceProjection D) ≤ r)
    {X : CMatrix m} (hx : matrixOpNorm X ≤ 1) :
    hsNorm (F X - matrixTraceProjection D X) ≤ r :=
  (hsNorm_apply_le_matrixMixedNorm (F - matrixTraceProjection D) X).trans
    ((mul_le_of_le_one_right (matrixMixedNorm_nonneg _) hx).trans hf)

/-- Contractions are tested after the smoother of (16). -/
theorem distance (hs : NormalSmooth W)
    (hf : matrixMixedNorm (heat W total - matrixTraceProjection D) ≤ (1/2)^49)
    (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
      hsNorm (X-Z) ≤ 1024 * Real.sqrt (matrixCoordinateEnergy W X) + (1/2)^48 := by
  obtain ⟨Y,hy,hq,he⟩ := hs X hx
  refine ⟨matrixTraceProjection D Y,matrixTraceProjection_mem D _,
    (matrixTraceProjection_matrixOpNorm_le D _).trans hy,?_⟩
  have hu := unit_bound hf hy
  have ht := finiteUCP_matrixPower_displacement W total Y
  rw [total_cast] at ht
  apply (triangle X Y _).trans
  apply (add_le_add hq ((triangle Y (heat W total Y) _).trans (add_le_add ht hu))).trans
  linarith only [he]

/-- Keeping the actual form on the right of the geometric estimate is
essential here. It supplies a second small factor in the energy bound. -/
theorem energy (hf : matrixMixedNorm (heat W total - matrixTraceProjection D) ≤ (1/2)^49)
    (X : CMatrix m) (hd : X ∈ D) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixCoordinateEnergy W X) ≤ (1/2)^48 := by
  have hu := unit_bound hf hx
  rw [matrixTraceProjection_eq_self D X hd,hsNorm_sub_comm] at hu
  have hn := (hsNorm_le_matrixOpNorm X).trans hx
  have ht := ((form_bounds W total X).1.trans (dot_cs _ _)).trans
    ((mul_le_of_le_one_left (hsNorm_nonneg _) hn).trans hu)
  rw [total_cast] at ht
  have hb := matrixIntertwiningEnergy_perturb_le m W W X (heat W total X)
  rw [matrixIntertwiningEnergy_eq_coordinate,matrixIntertwiningEnergy_eq_coordinate,
    rectHSNorm_eq_hsNorm] at hb
  have hl := pow_le_pow_left₀ (hsNorm_nonneg _) hu 2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [ht,hb,hl]⟩

/-- FINITE2.md (20), derived from the scalar gap on each nonzero projection,
the dimension bound, and the contraction-wise estimate (16). -/
theorem recover {d m h : ℕ} [NeZero d] [NeZero m] [NeZero h]
    (W : Fin (h+h) → UnitaryMatrix m) (P : MatrixScalarGapPartition W ((1/2:ℝ)^70))
    (hne : ∀ i, P.E i ≠ 0) (hm : m ≤ 3*d) (hs : NormalSmooth W) :
    ∃ D, Recovered (h := h) d W D := by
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

end
end MIPStar.Connes.Refine

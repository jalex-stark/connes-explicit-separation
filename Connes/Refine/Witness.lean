module

public import Connes.Refine.Pairing

@[expose] public section
/-!
# Clipped witnesses and the matching estimate

The witness construction from Lines.Witness is stated here for an arbitrary
number of steps n and gap δ. It uses the Gao–Yu–Zhi moment and truncation
lemmas under ThomGame.Analysis. The final matching argument reuses Lines' orthogonal
sum bounds with the new pairing estimate.
-/

namespace MIPStar.Connes.Refine

open ThomGame.Analysis Crown Finset
open Lines (gap gap_le half support_norm heat_real orthogonal_le pool_pair)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable section
variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ} {δ : ℝ}

/-- The interval to be discarded for the shorter power G. -/
def Bad (P : MatrixScalarGapPartition W gap) (n : ℕ) (δ : ℝ) (i j : Fin P.n) : Prop :=
  ∃ (lam : ℝ) (X : CMatrix m), X ≠ 0 ∧ P.E i * X = X ∧ X * P.E j = X ∧
    heat W n X = (lam : ℂ) • X ∧ 1/2 < lam ∧ δ < 1 - lam

/-- A test contraction X, an auxiliary vector U, and the original eigenvector V. -/
structure Witness (W : Fin h → UnitaryMatrix m) (n : ℕ) (δ : ℝ) (A B X U V : CMatrix m) : Prop where
  contract : matrixOpNorm X ≤ 1
  left : A * X = X
  right : X * B = X
  aux : A * U = U
  eigen : A * V = V
  image : A * heat W n V = heat W n V
  norm : hsNorm X ≤ hsNorm V
  small : hsNorm U ≤ hsNorm V
  solve : U - heat W n U = δ • V
  mass : hsNorm V ^ 2 = max (normalizedTrace A).re (normalizedTrace B).re
  pair : hsNorm V^2 / 32 ≤ (metric m).dot (heat W n V) X

variable [NeZero m] [NeZero h]

theorem witness (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)
    (hδ : 0 < δ) (hσ : matrixScalarMixingError P.E (heat W n) ≤ 1/8)
    {i j : Fin P.n} (hb : Bad P n δ i j) :
    ∃ X U V, Witness W n δ (P.E i) (P.E j) X U V := by
  obtain ⟨lam,Y,hy,hl,hr,he,ha,hb⟩ := hb
  let M := max (normalizedTrace (P.E i)).re (normalizedTrace (P.E j)).re
  have hm : 0 < M :=
    (matrixProjection_trace_re_pos (P.projection i) (hne i)).trans_le (le_max_left _ _)
  obtain ⟨V,hv,hvl,hvr,hvm,hve⟩ := exists_matrixRectangle_rescaled_eigenvector
    (heat W n) _ _ Y hy hl hr lam M hm he
  let F := matrixMarkovPowerCP W n
  let σ := matrixScalarMixingError P.E (heat W n)
  have hc (k : Fin P.n) (Z : CMatrix m) (hL : P.E k * Z = Z) (hR : Z * P.E k = Z) :
      hsNorm (F Z - (normalizedTrace Z / normalizedTrace (P.E k)) • P.E k) ≤ σ * hsNorm Z :=
    matrixScalarMixingError_hsNorm_le _ _ k Z hL hR
  have hmt := (matrixUCP_rectangular_moment_bounds F (matrixLazyMarkov_pow_one W n)
    _ _ (P.projection i) (P.projection j) (hne i) (hne j) lam σ (hc i) (hc j)
    V hv hvl hvr hvm hve).1
  have hs : σ ≤ 1/8 := hσ
  have hmt' : 1/16 * hsNorm (star V * V)^2 ≤ hsNorm V^2 := by
    rw [hvm]
    exact (mul_le_mul_of_nonneg_right (show 1/16 ≤ lam^2 - σ by
      nlinarith only [ha,hs]) (sq_nonneg _)).trans hmt
  let X := matrixALTTruncationContraction (1/16) V
  let t := δ / (1-lam)
  have ht : 0 ≤ t := div_nonneg hδ.le (hδ.trans hb).le
  have ht1 : t ≤ 1 := (div_le_one (hδ.trans hb)).mpr hb.le
  obtain ⟨hxl,hxr⟩ := matrixALTTruncationContraction_rectangle (1/16) (P.E i) (P.E j)
    V (P.projection j).isSelfAdjoint hvl hvr
  have hxn : matrixOpNorm X ≤ 1 := matrixALTTruncationContraction_norm _ (by norm_num) _
  rw [Complex.coe_smul] at hve
  refine ⟨X,t • V,V,hxn,hxl,hxr,?_,hvl,?_,?_,?_,?_,hvm,?_⟩
  · rw [Matrix.mul_smul,hvl]
  · rw [hve,Matrix.mul_smul,hvl]
  · apply (sq_le_sq₀ (hsNorm_nonneg _) (hsNorm_nonneg _)).mp
    rw [hvm]
    exact (support_norm (P.projection j) hxr hxn).trans (le_max_right _ _)
  · rw [hs_scale,abs_of_nonneg ht]
    exact mul_le_of_le_one_left (hsNorm_nonneg _) ht1
  · have ht' : t*(1-lam) = δ := div_mul_cancel₀ _ (hδ.trans hb).ne'
    rw [heat_real,hve,smul_smul,← sub_smul,← ht',mul_sub,mul_one]
  · have hp := matrixALTTruncation_pairing _ (by norm_num : (0:ℝ)<1/16) V hmt'
    rw [← metric_complex] at hp
    have h0 : 0 ≤ (metric m).dot V (matrixALTTruncation (1/16) V) :=
      (div_nonneg (sq_nonneg _) (by norm_num)).trans hp
    have h8 : Real.sqrt (1/16:ℝ) = 1/4 := by
      rw [show (1/16:ℝ) = (1/4)^2 by norm_num,Real.sqrt_sq (by norm_num)]
    unfold X
    rw [hve,Form.scale,matrixALTTruncationContraction,Complex.coe_smul,
      Form.scale',h8]
    linarith only [hp,mul_le_mul_of_nonneg_right ha.le h0]

end
end MIPStar.Connes.Refine

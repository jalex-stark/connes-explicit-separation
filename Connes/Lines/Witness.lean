module

public import Connes.Lines.Mixing
public import Connes.Lines.Test
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §6. A single edge in the intermediate interval yields a clipped
contraction with large overlap. We use the GYZ fourth moment and truncation
lemmas (ThomGame.Analysis.MatrixALTTruncation) with the common singular cutoff 8. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m}

/-- A test contraction X, an auxiliary vector U, and the original eigenvector V. -/
structure Witness (W : Fin h → UnitaryMatrix m) (A B X U V : CMatrix m) : Prop where
  contract : matrixOpNorm X ≤ 1
  left : A * X = X
  right : X * B = X
  aux : A * U = U
  eigen : A * V = V
  image : A * heat W steps V = heat W steps V
  norm : hsNorm X ≤ hsNorm V
  small : hsNorm U ≤ hsNorm V
  solve : U - heat W steps U = delta • V
  mass : hsNorm V ^ 2 = max (normalizedTrace A).re (normalizedTrace B).re
  pair : hsNorm V^2 / 32 ≤ (metric m).dot (heat W steps V) X

variable [NeZero m] [NeZero h]

omit [NeZero h] [NeZero m] in
theorem support_norm {B X : CMatrix m} (hb : IsStarProjection B)
    (hr : X * B = X) (hn : matrixOpNorm X ≤ 1) :
    hsNorm X^2 ≤ (normalizedTrace B).re := by
  have h := matrixTraceReal_mono m (matrixContraction_gram_le_support _ _ hb hr hn)
  have h' : (normalizedTrace (star X * X)).re ≤ (normalizedTrace B).re := by
    simpa only [matrixTraceReal,normalizedTrace_re] using h
  rwa [normalizedTrace_gram,Complex.ofReal_re] at h'

theorem witness (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)
    {i j : Fin P.n} (hb : Bad P i j) :
    ∃ X U V, Witness W (P.E i) (P.E j) X U V := by
  obtain ⟨lam,Y,hy,hl,hr,he,ha,hb⟩ := hb
  let M := max (normalizedTrace (P.E i)).re (normalizedTrace (P.E j)).re
  have hm : 0 < M :=
    (matrixProjection_trace_re_pos (P.projection i) (hne i)).trans_le (le_max_left _ _)
  obtain ⟨V,hv,hvl,hvr,hvm,hve⟩ := exists_matrixRectangle_rescaled_eigenvector
    (heat W steps) _ _ Y hy hl hr lam M hm he
  let F := matrixMarkovPowerCP W steps
  let σ := matrixScalarMixingError P.E (heat W steps)
  have hc (k : Fin P.n) (Z : CMatrix m) (hL : P.E k * Z = Z) (hR : Z * P.E k = Z) :
      hsNorm (F Z - (normalizedTrace Z / normalizedTrace (P.E k)) • P.E k) ≤ σ * hsNorm Z :=
    matrixScalarMixingError_hsNorm_le _ _ k Z hL hR
  have hmt := (matrixUCP_rectangular_moment_bounds F (matrixLazyMarkov_pow_one W steps)
    _ _ (P.projection i) (P.projection j) (hne i) (hne j) lam σ (hc i) (hc j)
    V hv hvl hvr hvm hve).1
  have hs : σ ≤ 1/8 := small_mixing P hne
  have hmt' : 1/16 * hsNorm (star V * V)^2 ≤ hsNorm V^2 := by
    rw [hvm]
    exact (mul_le_mul_of_nonneg_right (show 1/16 ≤ lam^2 - σ by
      nlinarith only [ha,hs]) (sq_nonneg _)).trans hmt
  let X := matrixALTTruncationContraction (1/16) V
  let t := delta / (1-lam)
  have ht : 0 ≤ t := div_nonneg delta_pos.le (delta_pos.trans hb).le
  have ht1 : t ≤ 1 := (div_le_one (delta_pos.trans hb)).mpr hb.le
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
  · have ht' : t*(1-lam) = delta := div_mul_cancel₀ _ (delta_pos.trans hb).ne'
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

#print axioms witness

end
end MIPStar.Connes.Lines

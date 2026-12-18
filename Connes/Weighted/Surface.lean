module

public import Connes.Weighted.Layer

@[expose] public section
/-! The normalized form of the unitary coarea estimate in
ThomGame.Analysis.MatrixSquareSpectralCoarea. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown Matrix MeasureTheory Finset
open Set (Ioi)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d : ℕ} {D : CMatrix d}

theorem hs_raw_sq (X : CMatrix d) :
    hsNorm X ^ 2 = rectHSNorm 1 X ^ 2 / d := by
  rw [← rectHSNorm_eq_hsNorm, rectHSNorm_sq, rectHSNorm_sq, Nat.cast_one, div_one]

theorem raw_hs [NeZero d] (X : CMatrix d) :
    rectHSNorm 1 X = Real.sqrt d * hsNorm X := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [← rectHSNorm_eq_hsNorm, rectHSNorm, rectHSNorm, Nat.cast_one, div_one,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd).ne']

theorem mass_layer (h : IsHermitian D) :
    IntegrableOn (fun s => hsNorm (matrixSquareSpectralCut D s)^2) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), hsNorm (matrixSquareSpectralCut D s)^2) = hsNorm D^2 := by
  have hi := matrixSquareSpectralCut_weighted_integrableOn h (1 : CMatrix d)
  simp only [Matrix.one_mul] at hi
  simp only [hs_raw_sq]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, matrixSquareSpectralCut_mass_integral h]

theorem motion_layer [NeZero d] (h : IsHermitian D) (u : UnitaryMatrix d) :
    IntegrableOn (fun s => disp u (matrixSquareSpectralCut D s)^2) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), disp u (matrixSquareSpectralCut D s)^2) ≤
      2 * hsNorm D * disp u D := by
  have hi := matrixSquareSpectralCut_intertwiner_integrable h h u.val
  have hm := (setIntegral_le_integral (s:=Ioi (0:ℝ)) hi
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans
      (matrixSquareSpectralCut_unitary_coarea h u)
  have eq (X : CMatrix d) :
      disp u X^2 = rectHSNorm 1 (X*u.val-u.val*X)^2 / d := by
    rw [disp_eq, hsNorm_sub_comm, hs_raw_sq]
  simp only [eq]
  refine ⟨hi.integrableOn.div_const _, ?_⟩
  rw [integral_div]
  apply (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)).trans_eq
  rw [raw_hs, raw_hs, disp_eq, hsNorm_sub_comm (u.val*D)]
  rw [div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne d) : (d:ℝ) ≠ 0)]
  rw [show 2 * (Real.sqrt d * hsNorm D) * (Real.sqrt d * hsNorm (D*u.val-u.val*D)) =
    2 * hsNorm D * hsNorm (D*u.val-u.val*D) * (Real.sqrt d)^2 by ring, Real.sq_sqrt (by positivity)]

variable {ι : Type} [Fintype ι]

def surface (U : ι → UnitaryMatrix d) (X : CMatrix d) : ℝ := ∑ i, disp (U i) X ^ 2

theorem surface_nonneg (U : ι → UnitaryMatrix d) (X : CMatrix d) : 0 ≤ surface U X :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem surface_single (U : ι → UnitaryMatrix d) (X : CMatrix d) (i : ι) :
    disp (U i) X ^ 2 ≤ surface U X :=
  single_le_sum (f:=fun i => disp (U i) X ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem surface_layer [NeZero d] (h : IsHermitian D) (hD : hsNorm D = 1)
    (U : ι → UnitaryMatrix d) {r : ℝ} (hu : ∀ i, disp (U i) D ≤ r) :
    IntegrableOn (fun s => surface U (matrixSquareSpectralCut D s)) (Ioi (0:ℝ)) ∧
    (∫ s in Ioi (0:ℝ), surface U (matrixSquareSpectralCut D s)) ≤
      Fintype.card ι * (2*r) := by
  have hi (i : ι) := (motion_layer h (U i)).1
  unfold surface
  refine ⟨integrable_finset_sum _ (fun i _ => hi i), ?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  calc
    _ ≤ ∑ _i : ι, 2*r := by
      apply sum_le_sum
      intro i _
      apply (motion_layer h (U i)).2.trans
      rw [hD,mul_one]
      exact mul_le_mul_of_nonneg_left (hu i) (by norm_num)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

#print axioms mass_layer
#print axioms surface_layer
end
end MIPStar.Connes.Weighted

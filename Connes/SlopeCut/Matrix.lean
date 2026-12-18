import Connes.MatrixSupport.Variation
import Connes.SlopeCut.Coarea

/-!
# A common spectral cut for a family of positive contractions

The spectral weights are the ones of AltPort.MatrixSpectralCut.
The two marginals give the variance term exactly.
-/
namespace MIPStar.Connes.SlopeCut
open MIPStar.Connes.MatrixSupport
open AltPort MeasureTheory Set
open Pulse (variance variance_eq)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero h] {m e : ℝ} {ι : Type*} [Fintype ι]
variable {Y : CMatrix d}

theorem weight_sum (hY : Matrix.IsHermitian Y) (U : Fin h → UnitaryMatrix d) :
    ∑ i, ∑ j, matrixEnergyWeight (matrixEigenbasisTuple hY U) i j *
      weight (hY.eigenvalues i) (hY.eigenvalues j) =
      matrixCoordinateEnergy U Y + variance Y / 2 := by
  unfold weight
  rw [matrixCoordinateEnergy_spectral hY,variance_eq hY,← FineCut.weight_sum
    (matrixEigenbasisTuple hY U) (fun i => hY.eigenvalues i - hY.eigenvalues i*hY.eigenvalues i),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [mul_add,Finset.sum_add_distrib]

theorem choose_cut (X : ι → CMatrix d) (hX : ∀ i, Matrix.IsHermitian (X i))
    (hp : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1) (U : Fin h → UnitaryMatrix d)
    (hm : 0 < m) (hm' : m ≤ 1/32) (he : 0 ≤ e)
    (hs : ((∑ i, matrixCoordinateEnergy U (X i)) + ∑ i, variance (X i)/2) *
      (∑ i, matrixCoordinateEnergy U (X i)) ≤ 6*m^3*e^2) :
    ∃ t ∈ Icc (1-2*m) (1-m/8),
      (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) t)) ≤ e := by
  have h0 (i : ι) (j : Fin d) : (hX i).eigenvalues j ∈ Icc (0:ℝ) 1 :=
    ⟨spectrum_nonneg_of_nonneg (hp i) ((hX i).eigenvalues_mem_spectrum_real j),
      (CFC.le_one_iff (R := ℝ) _ (hp i).isSelfAdjoint).mp (hu i)
        _ ((hX i).eigenvalues_mem_spectrum_real j)⟩
  let c := fun j : ι × (Fin d × Fin d) =>
    matrixEnergyWeight (matrixEigenbasisTuple (hX j.1) U) j.2.1 j.2.2
  let x := fun j : ι × (Fin d × Fin d) => (hX j.1).eigenvalues j.2.1
  let y := fun j : ι × (Fin d × Fin d) => (hX j.1).eigenvalues j.2.2
  have ho := increasing hm
  have hc := coarea (by linarith only [hm']) (by linarith only [hm]) ho.le c x y
    (fun _ => matrixEnergyWeight_nonneg _ _ _) (fun _ => h0 _ _) (fun _ => h0 _ _)
  obtain ⟨s,hz,ha⟩ := exists_le_intervalIntegral_average ho
    (weighted_spectralStep_intervalIntegrable _ _ c (curve ∘ x) (curve ∘ y))
  obtain ⟨t,ht,rfl⟩ := hits hm hz
  have h1 : t ≤ 1 := ht.2.trans (by linarith only [hm])
  have ha' := ha.trans (div_le_div_of_nonneg_right hc (sub_nonneg.mpr ho.le))
  simp only [c,x,y,Function.comp_apply,Fintype.sum_prod_type,cuts h1 (h0 _ _).2,
    weight_sum (hX _) U,Finset.sum_add_distrib,←matrixCoordinateEnergy_spectral (hX _) U] at ha'
  refine ⟨t,ht,?_⟩
  simp only [matrixSpectralCut_energy (hX _)]
  refine ha'.trans ((div_le_iff₀ (sub_pos.mpr ho)).mpr ?_)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg he (sub_nonneg.mpr ho.le),?_⟩
  linarith only [hs,mul_le_mul_of_nonneg_right (width hm) (sq_nonneg e)]

end
end MIPStar.Connes.SlopeCut

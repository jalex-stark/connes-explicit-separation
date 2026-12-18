import Connes.MatrixSupport.Variation
import Connes.BroadClip.Coarea

/-!
# A common spectral cut for a family of positive contractions

The spectral weights are the ones of AltPort.MatrixSpectralCut.
The two marginals give the variance term exactly.
-/
namespace MIPStar.Connes.BroadClip
open MIPStar.Connes.MatrixSupport
open AltPort MeasureTheory Set
open Pulse (variance)
open SlopeCut (weight_sum)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h : ℕ} [NeZero h] {a b e : ℝ} {ι : Type*} [Fintype ι]
variable {Y : CMatrix d}

theorem choose_cut (X : ι → CMatrix d) (hX : ∀ i, Matrix.IsHermitian (X i))
    (hp : ∀ i, 0 ≤ X i) (hu : ∀ i, X i ≤ 1) (U : Fin h → UnitaryMatrix d)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (he : 0 ≤ e)
    (hs : 9/2 * ((∑ i, matrixCoordinateEnergy U (X i)) + ∑ i, variance (X i)/2) *
      (∑ i, matrixCoordinateEnergy U (X i)) ≤ (e*(curve b-curve a))^2) :
    ∃ t ∈ Icc a b,
      (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) t)) ≤ e := by
  have h0 (i : ι) (j : Fin d) : (hX i).eigenvalues j ∈ Icc (0:ℝ) 1 :=
    ⟨spectrum_nonneg_of_nonneg (hp i) ((hX i).eigenvalues_mem_spectrum_real j),
      (CFC.le_one_iff (R := ℝ) _ (hp i).isSelfAdjoint).mp (hu i)
        _ ((hX i).eigenvalues_mem_spectrum_real j)⟩
  let c := fun j : ι × (Fin d × Fin d) =>
    matrixEnergyWeight (matrixEigenbasisTuple (hX j.1) U) j.2.1 j.2.2
  let x := fun j : ι × (Fin d × Fin d) => (hX j.1).eigenvalues j.2.1
  let y := fun j : ι × (Fin d × Fin d) => (hX j.1).eigenvalues j.2.2
  have ho := ascending ha (hab.le.trans hb) (ha.trans hab.le) hb hab
  have hc := coarea ho.le c x y
    (fun _ => matrixEnergyWeight_nonneg _ _ _) (fun _ => h0 _ _) (fun _ => h0 _ _)
  obtain ⟨s,hz,havg⟩ := exists_le_intervalIntegral_average ho
    (weighted_spectralStep_intervalIntegrable _ _ c (curve ∘ x) (curve ∘ y))
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hab.le (show ContinuousOn curve (Icc a b) from by unfold curve; fun_prop) hz
  have h1 : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have ha' := havg.trans (div_le_div_of_nonneg_right hc (sub_nonneg.mpr ho.le))
  simp only [c,x,y,Function.comp_apply,Fintype.sum_prod_type,cuts h1 (h0 _ _),
    weight_sum (hX _) U,Finset.sum_add_distrib,←matrixCoordinateEnergy_spectral (hX _) U] at ha'
  refine ⟨t,ht,?_⟩
  simp only [matrixSpectralCut_energy (hX _)]
  refine ha'.trans ((div_le_iff₀ (sub_pos.mpr ho)).mpr ?_)
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg he (sub_nonneg.mpr ho.le),?_⟩
  exact hs

end
end MIPStar.Connes.BroadClip

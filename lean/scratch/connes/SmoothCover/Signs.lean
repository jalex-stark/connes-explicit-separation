module

public import scratch.connes.SmoothCover.Raw

/-!
# Smoothing a subnormalized positive family

Gao–Yu–Zhi use sign sums on orthogonal projection families in
MatrixOrthogonalFamilyBounds. The same calculation works on a family
of effects dominated in sum by the identity. The two order inequalities
below give the key contraction estimate without orthogonality.
-/

@[expose] public section
namespace MIPStar.Connes.SmoothCover

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] {ι : Type*} [Fintype ι]

private theorem contraction_order {Y : CMatrix d} (hi : Y ≤ 1) (lo : -Y ≤ 1) :
    matrixOpNorm Y ≤ 1 := by
  have hY : IsSelfAdjoint Y := by
    have e := (sub_nonneg.mpr hi).isSelfAdjoint.star_eq
    rw [star_sub, star_one] at e
    change star Y = Y
    exact sub_right_injective e
  change ‖Y‖ ≤ 1
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := Y) hY with h | h
  · exact (CFC.le_one_iff (R := ℝ) Y hY).mp hi _ h
  · have he : algebraMap ℝ (CMatrix d) (-1) ≤ Y := by
      rw [map_neg, map_one]
      exact neg_le.mp lo
    exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum hY).mp he _ h)

theorem signed_contraction (D : ι → CMatrix d) (hd : ∀ i, 0 ≤ D i)
    (hs : (∑ i, D i) ≤ 1) (ε : ι → Bool) : matrixOpNorm (finiteSignSum D ε) ≤ 1 := by
  have hb (i : ι) (b : Bool) : finiteSign b • D i ≤ D i := by
    cases b
    · rw [show finiteSign false = -1 by rfl, neg_one_smul]
      exact neg_le_self (hd i)
    · rw [show finiteSign true = 1 by rfl, one_smul]
  apply contraction_order
  · exact (Finset.sum_le_sum (fun i _ => hb i (ε i))).trans hs
  · unfold finiteSignSum
    rw [← Finset.sum_neg_distrib]
    refine le_trans (Finset.sum_le_sum ?_) hs
    intro i _
    simpa only [finiteSign_not, neg_smul] using hb i (!(ε i))

variable [DecidableEq ι] {κ β : ℝ}

theorem smooth_effects (U : Fin h → UnitaryMatrix d) (T : CMatrix d →ₗ[ℂ] CMatrix d)
    (hc : FiniteUCPDefectControl U T κ β)
    (D : ι → CMatrix d) (hd : ∀ i, 0 ≤ D i) (hs : (∑ i, D i) ≤ 1) :
    (∑ i, matrixCoordinateEnergy U (T (D i))) ≤ β ^ 2 ∧
    Real.sqrt (∑ i, hsNorm (D i - T (D i)) ^ 2) ≤
      (Real.sqrt κ)⁻¹ * Real.sqrt (∑ i, matrixCoordinateEnergy U (D i)) + β := by
  constructor
  · rw [← matrixSignSum_expect_map_energy U T D]
    apply Finset.expect_le Finset.univ_nonempty
    intro ε _
    exact (Real.sqrt_le_iff.mp (hc.energy _ (signed_contraction D hd hs ε))).2
  · have he := sqrt_expect_sq_le_of_pointwise
      (fun ε : ι → Bool => hsNorm (finiteSignSum D ε - T (finiteSignSum D ε)))
      (fun ε : ι → Bool => Real.sqrt (matrixCoordinateEnergy U (finiteSignSum D ε)))
      (Real.sqrt κ)⁻¹ β (fun _ => hsNorm_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg κ)) hc.beta_nonneg
      (fun ε => hc.distance _ (signed_contraction D hd hs ε))
    simpa only [matrixSignSum_expect_defect_sq, Real.sq_sqrt (matrixCoordinateEnergy_nonneg U _),
      matrixSignSum_expect_energy] using he

end MIPStar.Connes.SmoothCover

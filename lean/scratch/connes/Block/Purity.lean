import scratch.connes.Block.Hull
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A finite second-moment average for a compact subset of a Euclidean space.
This replaces the Haar average in NORMALIZATION.md §6.1. Among convex combinations
of rank-one covariances choose the one of least Hilbert–Schmidt norm. Uniqueness
makes it invariant under every isometry of the original compact set. -/
namespace MIPStar.Connes.Block

open InnerProductSpace Finset Module
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Rank-one covariance. -/
def R (x : H) : H →L[ℝ] H := rankOne ℝ x x

/-- Hilbert–Schmidt pairing of two real endomorphisms. -/
def pPair (P Q : H →L[ℝ] H) :=
  let b := stdOrthonormalBasis ℝ H
  ∑ i, ⟪P (b i), Q (b i)⟫_ℝ

theorem pPair_rank (x : H) (T : H →L[ℝ] H) : pPair (R x) T = ⟪x, T x⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ H
  calc
    pPair (R x) T = ⟪x, T (∑ i, ⟪b i, x⟫_ℝ • b i)⟫_ℝ := by
      simp only [pPair, R, b, rankOne_apply, map_sum, map_smul, inner_sum,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm x]
    _ = _ := by rw [b.sum_repr' x]

variable {ι : Type} [Fintype ι]

/-- Weighted second moment of a finite family. -/
def cov (w : ι → ℝ) (z : ι → H) := ∑ i, w i • R (z i)

omit [FiniteDimensional ℝ H] in
theorem cov_apply (w : ι → ℝ) (z : ι → H) (x : H) :
    cov w z x = ∑ i, w i • (⟪z i,x⟫_ℝ • z i) := by
  simp only [cov, R, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, rankOne_apply]

theorem pPair_cov (w : ι → ℝ) (z : ι → H) (T : H →L[ℝ] H) :
    pPair (cov w z) T = ∑ i, w i * ⟪z i, T (z i)⟫_ℝ := by
  simp_rw [← pPair_rank]
  simp only [pPair, cov, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    sum_inner, real_inner_smul_left, Finset.mul_sum]
  exact sum_comm

theorem purity (w : ι → ℝ) (z : ι → H) :
    pPair (cov w z) (cov w z) = ∑ i, w i * ∑ j, w j * ⟪z i, z j⟫_ℝ^2 := by
  rw [pPair_cov]
  apply sum_congr rfl
  intro i _
  rw [cov_apply, inner_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (z j), sq]

theorem pPair_zero {P : H →L[ℝ] H} (h : pPair P P ≤ 0) : P = 0 := by
  let b := stdOrthonormalBasis ℝ H
  have hn : ∑ i, ‖P (b i)‖^2 ≤ 0 := by
    simpa only [pPair, b, real_inner_self_eq_norm_sq] using h
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖P (b i)‖)).mp
    (le_antisymm hn (sum_nonneg fun i _ => sq_nonneg _))
  have hz (i) : P (b i) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp (he i (mem_univ _))
  ext x
  rw [← b.sum_repr' x, map_sum]
  simp only [map_smul, hz, smul_zero, sum_const_zero, ContinuousLinearMap.zero_apply]

theorem pPair_mid (P Q : H →L[ℝ] H) :
    pPair ((1/2 : ℝ) • (P+Q)) ((1/2 : ℝ) • (P+Q)) =
      (1/2 : ℝ) * pPair P P + (1/2 : ℝ) * pPair Q Q - (1/4 : ℝ) * pPair (P-Q) (P-Q) := by
  simp only [pPair, Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- An isometry-invariant second moment, realized by a finite probability distribution. -/
theorem invariant_cov {S : Set H} (hc : IsCompact S) (hne : S.Nonempty) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → H),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ S) ∧
      ∀ y : ι → H, (∀ i, y i ∈ S) → (∀ i j, ⟪y i,y j⟫_ℝ = ⟪z i,z j⟫_ℝ) →
        cov w y = cov w z := by
  let K := convexHull ℝ (R '' S)
  have hR : Continuous (R (H := H)) := by
    exact (rankOne ℝ (E := H) (F := H)).continuous.clm_apply continuous_id
  have hK : IsCompact K := compact_hull (hc.image hR)
  have he : K.Nonempty := (hne.image R).mono (subset_convexHull ℝ _)
  have hcont : Continuous (fun P : H →L[ℝ] H => pPair P P) := by
    unfold pPair
    fun_prop
  obtain ⟨P,hP,hmin⟩ := hK.exists_isMinOn he hcont.continuousOn
  obtain ⟨ι,hi,w,t,hw,hs,ht,eq⟩ := mem_convexHull_iff_exists_fintype.mp hP
  choose z hz hz' using ht
  have hp : cov w z = P := by simp only [cov, hz', eq]
  refine ⟨ι, hi, w, z, hw, hs, hz, ?_⟩
  intro y hy hyz
  have hQ : cov w y ∈ K := mem_convexHull_of_exists_fintype w (fun i => R (y i))
    hw hs (fun i => ⟨y i,hy i,rfl⟩) rfl
  have hm : (1/2 : ℝ) • (cov w y + P) ∈ K := by
    rw [smul_add]
    exact convex_convexHull ℝ _ hQ hP (by norm_num) (by norm_num) (by norm_num)
  have hle : pPair P P ≤ pPair ((1/2 : ℝ) • (cov w y + P)) ((1/2 : ℝ) • (cov w y + P)) :=
    hmin hm
  have hq : pPair (cov w y) (cov w y) = pPair P P := by
    rw [← hp, purity, purity]
    simp only [hyz]
  rw [pPair_mid, hq] at hle
  rw [hp]
  exact sub_eq_zero.mp (pPair_zero (by linarith only [hle]))

#print axioms invariant_cov

end
end MIPStar.Connes.Block

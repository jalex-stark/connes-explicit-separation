module

public import Connes.Refine.Witness

@[expose] public section
/-! The matching argument from Lines.Pool and Lines.Matching with two
distinct errors for smoothing and 2^79 initial steps. -/

namespace MIPStar.Connes.Refine

open ThomGame.Analysis Crown Finset
open Lines (gap gap_le half orthogonal_le pool_pair)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable section
variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}

section Fixed

theorem small_decay (n : ℕ) (hn : steps ≤ n) : (1-gap)^n ≤ rho^4 := by
  have hbase : 0 ≤ 1 - gap := sub_nonneg.mpr gap_le
  have hle : 1 - gap ≤ 1 := sub_le_self _ (by norm_num [gap])
  have hk : 2^70 * (114*4) ≤ n := le_trans (by norm_num [steps]) hn
  apply (pow_le_pow_of_le_one hbase hle hk).trans
  rw [pow_mul,rho,← pow_mul (1/2:ℝ)]
  exact pow_le_pow_left₀ (pow_nonneg hbase _) half _

variable (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)

include hne in
theorem mixing (n : ℕ) (hn : steps ≤ n) :
    matrixScalarMixingError P.E (heat W n) ≤ rho^4 :=
  (P.scalarCornerError_le gap_le hne n).trans (small_decay n hn)

include hne in
theorem small_mixing : matrixScalarMixingError P.E (heat W steps) ≤ 1/8 :=
  (mixing P hne steps le_rfl).trans (by norm_num [rho])

include hne in
theorem not_bad_diag (i : Fin P.n) : ¬ Bad P steps delta i i := by
  rintro ⟨lam,X,hx,hl,hr,he,ha,hb⟩
  rcases matrixScalarMixingError_diagonal_eigenvalue (heat W steps)
    (matrixLazyMarkov_pow_trace W steps) P.E i X hx hl hr lam he with hv|hv
  · linarith only [hb,hv,delta_pos]
  · linarith only [ha,(le_abs_self _).trans (hv.trans (small_mixing P hne))]

end Fixed

variable {I : Type*} [Fintype I]

omit [NeZero m] in
theorem pool_solve (G : CMatrix m →ₗ[ℂ] CMatrix m) (U V : I → CMatrix m) {δ : ℝ}
    (hw : ∀ i, U i - G (U i) = δ • V i) :
    (∑ i, U i) - G (∑ i, U i) = δ • ∑ i, V i := by
  rw [map_sum, ← sum_sub_distrib, Finset.smul_sum]
  exact sum_congr rfl fun i _ => hw i

/-- Combining every witness incurs no dependence on the size of the matching. -/
theorem many (hs : NormalSmooth W) (A B X U V : I → CMatrix m)
    (ha : ∀ i, IsStarProjection (A i)) (hb : ∀ i, IsStarProjection (B i))
    (hl : Pairwise fun i j => A i * A j = 0) (hr : Pairwise fun i j => B i * B j = 0)
    (hw : ∀ i, Witness W steps delta (A i) (B i) (X i) (U i) (V i)) :
    ∑ i, ((normalizedTrace (A i)).re + (normalizedTrace (B i)).re) ≤ (1/2)^107 := by
  classical
  have hx := matrixOrthogonalRectangles_sum_contraction A B X ha hb hl hr
    (fun i => (hw i).left) (fun i => (hw i).right) (fun i => (hw i).contract)
  have hn := orthogonal_le A X V ha hl (fun i => (hw i).left)
    (fun i => (hw i).eigen) (fun i => (hw i).norm)
  have ho := orthogonal_le A U V ha hl (fun i => (hw i).aux)
    (fun i => (hw i).eigen) (fun i => (hw i).small)
  have hu := pool_solve (heat W steps) U V (fun i => (hw i).solve)
  have hq := matrixOrthogonalRectangles_sum_hsNorm_sq A V ha hl (fun i => (hw i).eigen)
  have hp := pool_pair (heat W steps) A V X ha hl (fun i => (hw i).eigen)
    (fun i => (hw i).image) (fun i => (hw i).left) (fun i => (hw i).pair)
  have ht := test W hs (∑ i, X i) (∑ i, U i) (∑ i, V i) hx hn hu ho
    (hp.trans_eq (heat_adj W steps (∑ i, V i) (∑ i, X i)))
  rw [hq] at ht
  calc
    _ ≤ ∑ i, 2 * hsNorm (V i)^2 := by
      apply sum_le_sum
      intro i _
      rw [(hw i).mass,two_mul]
      exact add_le_add (le_max_left ..) (le_max_right ..)
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [ht]

/-- Discarded endpoints have total relative mass at most 2⁻¹⁰⁷. -/
theorem matching (P : MatrixScalarGapPartition W gap) (hne : ∀ i, P.E i ≠ 0)
    (hs : NormalSmooth W) :
    ∃ B : Finset (Fin P.n), (∑ i ∈ B, (normalizedTrace (P.E i)).re) ≤ (1/2)^107 ∧
      ∀ i ∉ B, ∀ j ∉ B, ¬ Bad P steps delta i j := by
  obtain ⟨M,hm,hc⟩ := exists_finitePairMatching_cover (Bad P steps delta)
  refine ⟨finiteMatchingVertices M,?_,?_⟩
  · have hw (e : M) := witness P hne delta_pos (small_mixing P hne) (hm.1 e.val e.property).1
    choose X U V hw using hw
    have hl : Pairwise (fun e f : M => P.E e.val.1 * P.E f.val.1 = 0) :=
      fun _ _ h => P.orthogonal (fun h' => h (finitePairMatching_fst_injective hm h'))
    have hr : Pairwise (fun e f : M => P.E e.val.2 * P.E f.val.2 = 0) :=
      fun _ _ h => P.orthogonal (fun h' => h (finitePairMatching_snd_injective hm h'))
    have h := many hs (fun e : M => P.E e.val.1) (fun e : M => P.E e.val.2)
      X U V (fun e => P.projection e.val.1)
      (fun e => P.projection e.val.2) hl hr hw
    rw [finitePairMatching_endpoint_weight hm]
    rw [← sum_coe_sort M (fun e => (normalizedTrace (P.E e.1)).re +
      (normalizedTrace (P.E e.2)).re)]
    exact h
  · intro i hi j hj hab
    have hij : i ≠ j := by
      rintro rfl
      exact not_bad_diag P hne i hab
    exact (hc i j hab hij).elim hi hj

end
end MIPStar.Connes.Refine

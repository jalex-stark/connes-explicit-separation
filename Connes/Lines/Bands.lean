module

public import Connes.Lines.Eigen
public import Connes.Lines.Matching
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §6. The shorter power has no middle interval on retained
rectangles. After 256 repetitions these are precisely the spectral bands
needed by the checked high-eigenvalue reconstruction. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

theorem high_power {b : ℝ} (hb : 0 < b) (hd : 1-b ≤ delta) :
    1 - rho ≤ b^(2^8 : ℕ) := by
  have hh := one_add_mul_le_pow (by linarith only [hb] : -2 ≤ b-1) (2^8)
  rw [show 1 + (b - 1) = b by ring,show ((2^8 : ℕ) : ℝ) = 256 by norm_num] at hh
  have hr : 256*delta = rho := by norm_num [delta,rho]
  linarith only [hd,hh,hr]

theorem low_power {b : ℝ} (hb : 0 < b) (hd : b ≤ 1/2) :
    b^(2^8 : ℕ) ≤ rho :=
  (pow_le_pow_left₀ hb.le hd _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 252 ≤ (2^8:ℕ)))

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap)

theorem bands {i j : Fin P.n} (hn : ¬ Bad P i j) (a : ℝ) (X : CMatrix m)
    (hx : X ≠ 0) (hl : P.E i * X = X) (hr : X * P.E j = X)
    (he : heat W total X = (a : ℂ) • X) :
    (-rho ≤ a ∧ a ≤ rho) ∨ (1-rho ≤ a ∧ a ≤ 1) := by
  have hu := matrixUCP_real_eigenvalue_abs_le_one (matrixMarkovPowerCP W total)
    (matrixLazyMarkov_pow_one W total) (matrixLazyMarkov_pow_trace W total) a X hx he
  rw [Complex.coe_smul] at he
  by_cases ha : a ≤ rho
  · exact Or.inl ⟨(neg_nonpos.mpr rho_pos.le).trans
      (eigen_nonneg W (k := 2^8) hx he),ha⟩
  obtain ⟨b,hb,hv,hb'⟩ := lift_eigen W 8 (rho_pos.trans (lt_of_not_ge ha)) he
  have h₁ : 1/2 < b := by
    by_contra! ht
    exact ha (hb'.trans_le (low_power hb ht))
  have h₂ : 1-b ≤ delta := by
    by_contra! ht
    apply hn
    exact ⟨b,X,hx,hl,hr,by rw [Complex.coe_smul]; exact hv,h₁,ht⟩
  exact Or.inr ⟨(high_power hb h₂).trans_eq hb'.symm,(le_abs_self _).trans hu⟩

theorem retain (hne : ∀ i, P.E i ≠ 0) (hs : Twins.NormalSmooth W) :
    ∃ S : Finset (Fin P.n), IsStarProjection (∑ i : S, P.E i.val) ∧
      (normalizedTrace (1 - ∑ i : S, P.E i.val)).re ≤ (1/2)^245 ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ (a : ℝ) (X : CMatrix m), X ≠ 0 →
        P.E i * X = X → X * P.E j = X → heat W total X = (a : ℂ) • X →
        (-rho ≤ a ∧ a ≤ rho) ∨ (1-rho ≤ a ∧ a ≤ 1) := by
  obtain ⟨B,hb,hb'⟩ := matching P hne hs
  let S := Finset.univ \ B
  have hp : matrixRetainedBlockProjection P.E B = ∑ i : S, P.E i.val := by
    rw [Finset.sum_coe_sort]
    exact matrixRetainedBlockProjection_sum _ _ P.sum_one
  refine ⟨S,?_,?_,?_⟩
  · rw [← hp]
    exact matrixRetainedBlockProjection_isStarProjection _ _ P.projection P.orthogonal
  · rw [← hp,matrixRetainedBlockProjection_trace]
    exact hb
  · intro i hi j hj
    exact bands P (hb' _ (Finset.mem_sdiff.mp hi).2 _ (Finset.mem_sdiff.mp hj).2)

#print axioms retain

end
end MIPStar.Connes.Lines

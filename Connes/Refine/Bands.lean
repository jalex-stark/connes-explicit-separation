module

public import Connes.Refine.Matching

@[expose] public section
/-!
# Dyadic powers on the retained rectangles

Generalize the square-root argument in Lines.Eigen to any even number
of steps. The matching threshold used here localizes the spectrum
after 128 repetitions of the short power.
-/

namespace MIPStar.Connes.Refine

open ThomGame.Analysis Crown
open Lines (gap heat_real)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

noncomputable section

section Eigen

variable {m h : ℕ} [NeZero m] (W : Fin h → UnitaryMatrix m)
variable {L : ℕ} (hl : Even L)

include hl

theorem positive (k : ℕ) (X : CMatrix m) :
    0 ≤ (metric m).dot X (heat W (L*k) X) := by
  obtain ⟨n,hn⟩ := hl.mul_right k
  rw [hn,heat,pow_add,Module.End.mul_apply]
  rw [← heat_adj W n]
  exact (metric m).pos _

theorem eigen_nonneg {k : ℕ} {X : CMatrix m} {a : ℝ} (hx : X ≠ 0)
    (ha : heat W (L*k) X = a • X) : 0 ≤ a := by
  have hv := positive W hl k X
  rw [ha,Form.scale',metric_self] at hv
  exact nonneg_of_mul_nonneg_left hv
    (sq_pos_of_ne_zero ((hsNorm_eq_zero_iff X).not.mpr hx))

theorem root_step {k : ℕ} {X : CMatrix m} {a : ℝ} (ha : 0 < a)
    (hs : heat W (L*(k*2)) X = a • X) :
    heat W (L*k) X = Real.sqrt a • X := by
  have h' : heat W (L*k) (heat W (L*k) X) = a • X := by
    rw [← mul_assoc,mul_two,heat,pow_add,Module.End.mul_apply] at hs
    exact hs
  by_contra hn
  have hy : heat W (L*k) (heat W (L*k) X - Real.sqrt a • X) =
      (-Real.sqrt a) • (heat W (L*k) X - Real.sqrt a • X) := by
    rw [map_sub,heat_real,h',neg_smul,smul_sub,smul_smul,
      ← sq,Real.sq_sqrt ha.le,neg_sub]
  exact (neg_lt_zero.mpr (Real.sqrt_pos.mpr ha)).not_ge
    (eigen_nonneg W hl (sub_ne_zero.mpr hn) hy)

/-- Recover a G-eigenvector from an eigenvector of a dyadic power. -/
theorem lift_eigen (n : ℕ) {X : CMatrix m} {a : ℝ} (ha : 0 < a)
    (hs : heat W (L*2^n) X = a • X) :
    ∃ b : ℝ, 0 < b ∧ heat W L X = b • X ∧ a = b^(2^n : ℕ) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,mul_one] at hs
    exact ⟨a,ha,hs,by rw [pow_zero,pow_one]⟩
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨b,hb,he,hm⟩ := ih (Real.sqrt_pos.mpr ha) (root_step W hl ha hs)
    exact ⟨b,hb,he,by rw [pow_succ,pow_mul,← hm,Real.sq_sqrt ha.le]⟩

end Eigen

theorem steps_even : Even steps := ⟨2^78, rfl⟩

theorem high_power {b : ℝ} (hb : 0 < b) (hd : 1-b ≤ delta) :
    1 - rho ≤ b^(2^7 : ℕ) := by
  have hh := one_add_mul_le_pow (by linarith only [hb] : -2 ≤ b-1) (2^7)
  rw [show 1 + (b - 1) = b by ring,show ((2^7 : ℕ) : ℝ) = 128 by norm_num] at hh
  have hr : 128*delta = rho := by norm_num [delta,rho]
  linarith only [hd,hh,hr]

theorem low_power {b : ℝ} (hb : 0 < b) (hd : b ≤ 1/2) :
    b^(2^7 : ℕ) ≤ rho :=
  (pow_le_pow_left₀ hb.le hd _).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num : 114 ≤ (2^7:ℕ)))

variable {m h : ℕ} [NeZero m] [NeZero h] {W : Fin h → UnitaryMatrix m}
    (P : MatrixScalarGapPartition W gap)

theorem bands {i j : Fin P.n} (hn : ¬ Bad P steps delta i j) (a : ℝ) (X : CMatrix m)
    (hx : X ≠ 0) (hl : P.E i * X = X) (hr : X * P.E j = X)
    (he : heat W total X = (a : ℂ) • X) :
    (-rho ≤ a ∧ a ≤ rho) ∨ (1-rho ≤ a ∧ a ≤ 1) := by
  have hu := matrixUCP_real_eigenvalue_abs_le_one (matrixMarkovPowerCP W total)
    (matrixLazyMarkov_pow_one W total) (matrixLazyMarkov_pow_trace W total) a X hx he
  rw [Complex.coe_smul] at he
  by_cases ha : a ≤ rho
  · exact Or.inl ⟨(neg_nonpos.mpr rho_pos.le).trans
      (eigen_nonneg W steps_even (k := 2^7) hx he),ha⟩
  obtain ⟨b,hb,hv,hb'⟩ := lift_eigen W steps_even 7 (rho_pos.trans (lt_of_not_ge ha)) he
  have h₁ : 1/2 < b := by
    by_contra! ht
    exact ha (hb'.trans_le (low_power hb ht))
  have h₂ : 1-b ≤ delta := by
    by_contra! ht
    apply hn
    exact ⟨b,X,hx,hl,hr,by rw [Complex.coe_smul]; exact hv,h₁,ht⟩
  exact Or.inr ⟨(high_power hb h₂).trans_eq hb'.symm,(le_abs_self _).trans hu⟩

theorem retain (hne : ∀ i, P.E i ≠ 0) (hs : NormalSmooth W) :
    ∃ S : Finset (Fin P.n), IsStarProjection (∑ i : S, P.E i.val) ∧
      (normalizedTrace (1 - ∑ i : S, P.E i.val)).re ≤ (1/2)^107 ∧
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

end
end MIPStar.Connes.Refine

import Connes.Dinur.BridgeJoin.Pair

/-! Real pairings and squared operator bounds on the finite input spaces. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

def ip (x y : ι → ℂ) : ℝ := (star x ⬝ᵥ y).re

theorem ip_inner (x y : ι → ℂ) : ip x y =
    (inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y : EuclideanSpace ℂ ι)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

theorem ip_sym (x y : ι → ℂ) : ip x y = ip y x := by
  rw [ip_inner, ip_inner, ← Complex.conj_re (inner ℂ _ _), inner_conj_symm]

theorem ip_self (x : ι → ℂ) : ip x x = BridgeJoin.sq x := rfl

theorem cauchy (x y : ι → ℂ) : ip x y ^ 2 ≤ BridgeJoin.sq x * BridgeJoin.sq y := by
  rw [ip_inner, sq_norm, sq_norm, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)) 2

theorem ip_adj (A : Op ι) (x y : ι → ℂ) : ip (A *ᵥ x) y = ip x (Aᴴ *ᵥ y) := by
  rw [ip, ip, star_mulVec, dotProduct_mulVec]

theorem ip_adj' (A : Op ι) (x y : ι → ℂ) : ip x (A *ᵥ y) = ip (Aᴴ *ᵥ x) y := by
  rw [ip_adj, conjTranspose_conjTranspose]

theorem ip_sub_r (x y z : ι → ℂ) : ip x (y-z) = ip x y - ip x z := by
  simp only [ip, dotProduct_sub, Complex.sub_re]

theorem ip_sub_l (x y z : ι → ℂ) : ip (x-y) z = ip x z - ip y z := by
  rw [ip_sym, ip_sub_r, ip_sym z x, ip_sym z y]

theorem ip_smul_r (x y : ι → ℂ) (r : ℝ) : ip x (r • y) = r * ip x y := by
  simp [ip, dotProduct_smul, Complex.real_smul]

theorem ip_smul_l (x y : ι → ℂ) (r : ℝ) : ip (r • x) y = r * ip x y := by
  rw [ip_sym, ip_smul_r, ip_sym y x]

theorem ip_sum_r (x : ι → ℂ) (y : Ω → ι → ℂ) :
    ip x (∑ o, y o) = ∑ o, ip x (y o) := by simp only [ip, dotProduct_sum, Complex.re_sum]

theorem sq_scale (r : ℝ) (x : ι → ℂ) : BridgeJoin.sq (r • x) = r ^ 2 * BridgeJoin.sq x := by
  rw [← ip_self, ip_smul_l, ip_smul_r, ip_self, pow_two, mul_assoc]

theorem sq_sub (x y : ι → ℂ) : BridgeJoin.sq (x-y) = BridgeJoin.sq x + BridgeJoin.sq y - 2 * ip x y := by
  rw [← ip_self, ip_sub_l, ip_sub_r, ip_sub_r, ip_sym y x, ip_self, ip_self]
  ring

theorem sq_gram (A : Op ι) (x : ι → ℂ) : BridgeJoin.sq (A *ᵥ x) = ip x (gram A *ᵥ x) := by
  rw [← ip_self, ip_adj, mulVec_mulVec, gram]

/-- All-vector squared norm bound. -/
def Small (A : Op ι) (v : ℝ) : Prop := ∀ x : ι → ℂ, BridgeJoin.sq (A *ᵥ x) ≤ v * BridgeJoin.sq x

theorem Small.adjoint {A : Op ι} {v : ℝ} (h : Small A v) (hv : 0 ≤ v) :
    Small Aᴴ v := by
  intro x
  rcases (sq_nonnegative (Aᴴ *ᵥ x)).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg hv (sq_nonnegative _)
  have hc := cauchy x (A *ᵥ (Aᴴ *ᵥ x))
  rw [ip_adj', ip_self] at hc
  apply le_of_mul_le_mul_right _ he
  rw [← pow_two]
  exact hc.trans ((mul_le_mul_of_nonneg_left (h _) (sq_nonnegative _)).trans
    (by exact le_of_eq (by ring)))

variable [DecidableEq ι]

theorem sq_unit {A : Op ι} (h : Aᴴ * A = 1) (x : ι → ℂ) : BridgeJoin.sq (A *ᵥ x) = BridgeJoin.sq x := by
  rw [sq_gram, gram, h, one_mulVec, ip_self]

theorem small_gram {A : Op ι} {v : ℝ} (h : gram A ≤ v • (1 : Op ι)) : Small A v := by
  intro x
  have hn := (Complex.nonneg_iff.mp ((sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at hn
  rw [sq_gram, ← ip_self, ← ip_smul_r]
  exact sub_nonneg.mp hn

/-- The convexity estimate is proved in operator order by expanding the sum
of the squared deviations from the mean. -/
theorem gram_mean (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (ht : ∑ o, w o = 1)
    (A : Ω → Op ι) : gram (∑ o, w o • A o) ≤ ∑ o, w o • gram (A o) := by
  let C := ∑ o, w o • A o
  have h : 0 ≤ ∑ o, w o • gram (A o - C) :=
    sum_nonneg fun o _ => smul_nonneg (hw o) (posSemidef_conjTranspose_mul_self _).nonneg
  have hs : ∑ o, w o • (A o)ᴴ = Cᴴ := by
    simp only [C, conjTranspose_sum, conjTranspose_smul, star_trivial]
  have ha : ∑ o, w o • (A o - C) = 0 := by
    rw [show (∑ o, w o • (A o - C)) = C - (∑ o, w o) • C by
      simp only [C, smul_sub, sum_sub_distrib, Finset.sum_smul], ht, one_smul, sub_self]
  simp only [gram, conjTranspose_sub, Matrix.sub_mul, smul_sub, sum_sub_distrib] at h
  have h₁ : (∑ o, w o • (Cᴴ * (A o - C))) = 0 := by
    simp_rw [← Matrix.mul_smul, ← Matrix.mul_sum, ha, Matrix.mul_zero]
  rw [h₁, sub_zero] at h
  simp only [Matrix.mul_sub, smul_sub, sum_sub_distrib] at h
  have h₂ : (∑ o, w o • ((A o)ᴴ * C)) = Cᴴ * C := by
    simp_rw [← Matrix.smul_mul, ← Matrix.sum_mul, hs]
  rw [h₂] at h
  exact sub_nonneg.mp h

theorem gram_mean_le_one (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (ht : ∑ o, w o = 1)
    (A : Ω → Op ι) (h : ∀ o, gram (A o) ≤ 1) : gram (∑ o, w o • A o) ≤ 1 := by
  refine (gram_mean w hw ht A).trans ?_
  refine (sum_le_sum fun o _ => smul_le_smul_of_nonneg_left (h o) (hw o)).trans ?_
  rw [← Finset.sum_smul, ht, one_smul]

#print axioms Small.adjoint
#print axioms gram_mean_le_one

end MIPStar.Connes.Dinur.BridgeWalsh

module

public import Connes.MatrixSupport.Signs
public import Connes.GyzInterface

/-!
# Two distinguished signs in a square

We use the uniform finite average of Gao–Yu–Zhi's full sign cube.
After weighting the square by the signs at different coordinates i
and j, only the two pairings (i,j) and (j,i) survive.
-/

@[expose] public section
namespace MIPStar.Connes.Moment
open MIPStar.Connes.MatrixSupport

open AltPort
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem signs (i j k l : ι) (hij : i ≠ j) :
    (𝔼 ε : ι → Bool, (finiteSign (ε i) * finiteSign (ε j)) *
      (finiteSign (ε k) * finiteSign (ε l))) =
      (if i = k then if j = l then 1 else 0 else 0) +
      (if i = l then if j = k then 1 else 0 else 0) := by
  by_cases hi : i = k
  · subst k
    have h (a b c : Bool) : finiteSign a * finiteSign b * (finiteSign a * finiteSign c) =
        finiteSign b * finiteSign c := by
      rw [mul_mul_mul_comm,←pow_two,finiteSign_sq,one_mul]
    simp only [h,finiteSign_expect_mul,ite_true,if_neg hij.symm,ite_self,add_zero]
  by_cases hl : i = l
  · subst l
    have h (a b c : Bool) : finiteSign a * finiteSign b * (finiteSign c * finiteSign a) =
        finiteSign b * finiteSign c := by
      rw [mul_comm (finiteSign c),mul_mul_mul_comm,←pow_two,finiteSign_sq,one_mul]
    simp only [h,finiteSign_expect_mul,ite_true,if_neg hi,zero_add]
  rw [if_neg hi,if_neg hl,zero_add]
  let f (ε : ι → Bool) := finiteSign (ε i) * finiteSign (ε j) *
    (finiteSign (ε k) * finiteSign (ε l))
  have he : (𝔼 ε, f ε) = -(𝔼 ε, f ε) := by
    rw [← Finset.expect_neg_distrib]
    apply Fintype.expect_equiv (finiteSignFlip i)
    intro ε
    simp only [f,finiteSignFlip_same,finiteSignFlip_other i j hij.symm,
      finiteSignFlip_other i k (Ne.symm hi),finiteSignFlip_other i l (Ne.symm hl),finiteSign_not,neg_mul,neg_neg]
  exact eq_zero_of_neg_eq he.symm

variable {d : ℕ} (X : ι → CMatrix d)

omit [DecidableEq ι] in
theorem expand (ε : ι → Bool) :
    finiteSignSum X ε * finiteSignSum X ε =
      ∑ i, ∑ j, (finiteSign (ε i) * finiteSign (ε j)) • (X i * X j) := by
  simpa only [mul_one] using matrixSignSum_sandwich X ε 1

theorem second_moment :
    (𝔼 ε : ι → Bool, finiteSignSum X ε * finiteSignSum X ε) = ∑ i, X i * X i := by
  simpa only [mul_one,matrixBlockPinch] using matrixSignSum_expect_sandwich X 1

theorem paired (i j : ι) (hne : i ≠ j) :
    (𝔼 ε : ι → Bool, (finiteSign (ε i) * finiteSign (ε j)) •
      (finiteSignSum X ε * finiteSignSum X ε)) = X i * X j + X j * X i := by
  simp only [expand,Finset.smul_sum,smul_smul,Finset.expect_sum_comm,
    matrix_expect_real_smul,signs _ _ _ _ hne]
  simp only [add_smul,ite_smul,one_smul,zero_smul,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end MIPStar.Connes.Moment

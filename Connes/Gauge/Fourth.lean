module

public import Connes.Moment.Pairs

/-!
# Fourth moment controlled by covariance

Put A = ∑ Xᵢ². For self-adjoint Xᵢ, averaging (∑ εᵢXᵢ)⁴
gives at most A² + 2∑ Xᵢ A Xᵢ. Refine Moment.Fourth to retain the
factor A in the output 3A. This is necessary for a relative error.
-/

@[expose] public section
namespace MIPStar.Connes.Gauge

open ThomGame.Analysis Moment
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {ι : Type*} [Fintype ι] {d : ℕ}

private theorem reflected (A B : CMatrix d) (h : star A = B) :
    A * (A+B) + B * (B+A) ≤ (A*B+B*A) + (A*B+B*A) := by
  have h₁ : star B = A := by rw [←h,star_star]
  have he := star_mul_self_nonneg (A-B)
  rw [star_sub,h,h₁] at he
  rw [←sub_nonneg]
  convert he using 1
  noncomm_ring

theorem sandwich_le {X : ι → CMatrix d} (h : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) :
    (∑ i, ∑ j, X i * X j * (X j * X i)) ≤ (∑ i, X i * X i) := by
  apply Finset.sum_le_sum
  intro i _
  have he := star_left_conjugate_le_conjugate hu (X i)
  rw [(h i).star_eq,mul_one,Finset.mul_sum,Finset.sum_mul] at he
  simpa only [mul_assoc] using he

theorem crossing_le {X : ι → CMatrix d} (h : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) :
    (∑ i, ∑ j, X i * X j * (X i * X j + X j * X i)) ≤ (∑ i, X i * X i) + (∑ i, X i * X i) := by
  let g (i j : ι) := X i * X j * (X j * X i)
  let f (i j : ι) := X i * X j * (X i * X j + X j * X i)
  have he (i j : ι) : f i j + f j i ≤ (g i j + g j i) + (g i j + g j i) :=
    reflected (X i * X j) (X j * X i) (by rw [StarMul.star_mul,(h i).star_eq,(h j).star_eq])
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => he i j
  simp only [Finset.sum_add_distrib] at ht
  have hf : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  have hg : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := Finset.sum_comm
  rw [hf,hg] at ht
  have hs : (∑ i, ∑ j, g i j) ≤ (∑ i, X i * X i) := sandwich_le h hu
  have hk := add_le_add hs hs
  have hb := ht.trans (add_le_add hk hk)
  rw [← two_smul ℝ, ← two_smul ℝ ((∑ i, X i * X i) + (∑ i, X i * X i))] at hb
  have hc := smul_le_smul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)
  rwa [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),
    inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at hc

variable [DecidableEq ι]

private theorem one_word {X : ι → CMatrix d} (h : ∀ i, IsSelfAdjoint (X i)) (i j : ι) :
    (𝔼 ε : ι → Bool, ((finiteSign (ε i) * finiteSign (ε j)) • (X i * X j)) *
      (finiteSignSum X ε * finiteSignSum X ε)) ≤
      (if i = j then X i * X i * (∑ k, X k * X k) else 0) +
      X i * X j * (X i * X j + X j * X i) := by
  have hf (r : ℝ) (Y : CMatrix d) :
      (r • (X i * X j)) * Y = (X i * X j) * (r • Y) := by rw [smul_mul_assoc,mul_smul_comm]
  simp only [hf,← Finset.mul_expect]
  by_cases hij : i = j
  · subst j
    simp only [←pow_two,finiteSign_sq,one_smul,ite_true]
    simp only [pow_two,second_moment]
    have hp := star_mul_self_nonneg (X i * X i)
    rw [StarMul.star_mul,(h i).star_eq] at hp
    rw [mul_add]
    exact le_add_of_nonneg_right (add_nonneg hp hp)
  rw [paired X i j hij,ite_eq_right hij,zero_add]

theorem fourth {X : ι → CMatrix d} (h : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) :
    (𝔼 ε : ι → Bool, (finiteSignSum X ε * finiteSignSum X ε) *
      (finiteSignSum X ε * finiteSignSum X ε)) ≤ (3:ℝ) • (∑ i, X i * X i) := by
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => one_word h i j
  simp only [← Finset.expect_sum_comm,← Finset.sum_mul,←expand,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true] at ht
  have hz : 0 ≤ ∑ i, X i * X i :=
    Finset.sum_nonneg fun i _ => by simpa only [(h i).star_eq] using star_mul_self_nonneg (X i)
  have he := Commute.mul_nonneg hz (sub_nonneg.mpr hu)
    ((Commute.one_right _).sub_right (Commute.refl _))
  rw [mul_sub,mul_one,sub_nonneg] at he
  have hp := add_le_add he (crossing_le h hu)
  refine ht.trans (hp.trans_eq ?_)
  rw [show (3:ℝ) = 1+(1+1) by norm_num,add_smul,add_smul,one_smul]

end MIPStar.Connes.Gauge

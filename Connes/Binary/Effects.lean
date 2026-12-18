module

public import LeanMipstar.Game.Basic

@[expose] public section
/-! Elementary estimates for general commuting POVMs. No idempotence
assumption is made on an effect. -/
namespace MIPStar.Connes.Binary

open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem re_symm (x y : H) : (⟪x,y⟫_ℂ).re = (⟪y,x⟫_ℂ).re := by
  rw [← inner_conj_symm, Complex.conj_re]

theorem re_map_symm {B : H →L[ℂ] H} (hb : B.IsPositive) (x y : H) :
    (⟪x,B y⟫_ℂ).re = (⟪y,B x⟫_ℂ).re := by
  rw [← hb.inner_left_eq_inner_right, re_symm]

/-- Young's inequality with a positive operator defining the quadratic form. -/
theorem young {B : H →L[ℂ] H} (hb : B.IsPositive) (x y : H) (t : ℝ) :
    2*t*(⟪x,B y⟫_ℂ).re ≤ t^2 * (⟪x,B x⟫_ℂ).re + (⟪y,B y⟫_ℂ).re := by
  have h := hb.re_inner_nonneg_right ((t : ℂ) • x - y)
  change 0 ≤ (⟪(t : ℂ) • x - y,B ((t : ℂ) • x - y)⟫_ℂ).re at h
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,re_map_symm hb y x] at h
  linarith only [h]

variable [CompleteSpace H]

/-- The two complementary effects commute. Their inner product on the
state need only be nonnegative, and is retained in the path estimate. -/
theorem complement_nonneg {P Q : H →L[ℂ] H} (hp : P.IsPositive)
    (hq : Q.IsPositive) (hs : P + Q = 1) (ψ : H) :
    0 ≤ (⟪P ψ,Q ψ⟫_ℂ).re := by
  have hc : Commute P Q := by
    have h : Q = 1 - P := by rw [← hs,add_sub_cancel_left]
    rw [h]
    exact (Commute.one_right P).sub_right (Commute.refl P)
  rw [hp.inner_left_eq_inner_right]
  rw [← ContinuousLinearMap.nonneg_iff_isPositive] at hp hq
  have hn := Commute.mul_nonneg hp hq hc
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hn
  exact hn.re_inner_nonneg_right ψ

/-- For a commuting positive B and an effect P, the B-energy of Pψ
is at most the joint probability on the original state. -/
theorem sandwich {P B : H →L[ℂ] H} (hp : P.IsPositive) (hp' : P ≤ 1)
    (hb : B.IsPositive) (hc : Commute P B) (ψ : H) :
    (⟪P ψ,B (P ψ)⟫_ℂ).re ≤ (⟪ψ,P (B ψ)⟫_ℂ).re := by
  have hpc := hp
  rw [← ContinuousLinearMap.nonneg_iff_isPositive] at hp hb
  have hq := Commute.mul_nonneg hp (sub_nonneg.mpr hp')
    ((Commute.one_right P).sub_right (Commute.refl P))
  have hr := Commute.mul_nonneg hq hb (hc.mul_left ((Commute.one_left B).sub_left hc))
  rw [mul_sub, mul_one, sub_mul, mul_assoc, ContinuousLinearMap.nonneg_iff_isPositive] at hr
  have hn := hr.re_inner_nonneg_right ψ
  change 0 ≤ (⟪ψ,P (B ψ) - P (P (B ψ))⟫_ℂ).re at hn
  rw [inner_sub_right, Complex.sub_re] at hn
  have he : P (B ψ) = B (P ψ) := congrArg (fun T : H →L[ℂ] H => T ψ) hc.eq
  rw [hpc.inner_left_eq_inner_right, ← he]
  exact sub_nonneg.mp hn

variable {X Y A B : Type*} [Fintype A] [Fintype B]

theorem alice_le_one (S : CoStrategy X Y A B H) (x a) : S.alice x a ≤ 1 := by
  rw [← S.alice_sum x]
  exact Finset.single_le_sum (fun a _ =>
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.alice_pos x a)) (Finset.mem_univ a)

theorem joint_bound (S : CoStrategy X Y A B H) (x y a b) :
    (⟪S.alice x a S.ψ,S.bob y b (S.alice x a S.ψ)⟫_ℂ).re ≤ S.corr x y a b :=
  sandwich (S.alice_pos x a) (alice_le_one S x a) (S.bob_pos y b) (S.comm x y a b) _

/-- A single Bob effect controls the overlap of amplitudes for any two
questions and answers of Alice. -/
theorem mixed (S : CoStrategy X Y A B H) (x x' y a a' b) (t : ℝ) :
    2*t*(⟪S.alice x a S.ψ,S.bob y b (S.alice x' a' S.ψ)⟫_ℂ).re ≤
      t^2 * S.corr x y a b + S.corr x' y a' b :=
  (young (S.bob_pos y b) _ _ t).trans (add_le_add
    (mul_le_mul_of_nonneg_left (joint_bound S x y a b) (sq_nonneg t))
    (joint_bound S x' y a' b))

#print axioms complement_nonneg
#print axioms mixed

end
end MIPStar.Connes.Binary

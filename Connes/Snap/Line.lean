import Connes.GyzInterface
import Connes.ShortLine.Residual

/-!
# Direct approximation of vectors of small short-time energy

The first term uses the separation of the low spectrum. The second is
the squared sine of the angle paid for the chosen block isometry.
-/
namespace MIPStar.Connes.Snap
open AltPort
open ShortLine (proj dirichlet residual angle)
open scoped InnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] {T : H →L[ℂ] H} {r : ℝ}

theorem near (ht : T.toLinearMap.IsSymmetric) {b : ℝ} {u x : H}
    (hu : ‖u‖ = 1) (he : T u = (b:ℂ) • u) (hb : b ≤ 1)
    (hn : ‖T-proj u‖ ≤ 1/2) (hx : x ≠ 0) (hr : 0 ≤ r)
    (hs : dirichlet T x ≤ 15/2*r*‖x‖^2) (y : H) :
    ‖y-proj x y‖^2 ≤ 8*dirichlet T y + 20*r*‖y‖^2 := by
  have h := angle hu hx (r:=15*r) (by linarith only [hs,residual ht he hb hn x])
  have hp := ((proj u-proj x).le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply] at hp
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hp'
  have ha := norm_add_le (y-proj u y) (proj u y-proj x y)
  rw [sub_add_sub_cancel] at ha
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2,hp',residual ht he hb hn y,
    sq_nonneg (3*‖y-proj u y‖ - ‖proj u y-proj x y‖)]

theorem small (hn : ‖T‖ ≤ 1/2) (hr : 0 ≤ r) (y : H) :
    ‖y‖^2 ≤ 8*dirichlet T y + 20*r*‖y‖^2 := by
  have h := (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hi : (inner ℂ y (T y)).re ≤ ‖y‖ * ‖T y‖ := re_inner_le_norm (𝕜:=ℂ) y (T y)
  unfold dirichlet
  linarith only [hi,mul_le_mul_of_nonneg_left h (norm_nonneg y),sq_nonneg ‖y‖,
    mul_nonneg hr (sq_nonneg ‖y‖)]

theorem select {a : ℝ} (B : OrthonormalBasis ι ℂ H) (b : ι → ℝ)
    (ht : T.toLinearMap.IsSymmetric) (hT : ∀ i, T (B i) = (b i:ℂ) • B i)
    (h₀ : 0 ≤ r) (hr : a ≤ 1/32)
    (hb : ∀ i, |b i| ≤ 1/2 ∨ (1-8/9*a ≤ b i ∧ b i ≤ 1))
    (hu : ∀ i j, 1-8/9*a ≤ b i → 1-8/9*a ≤ b j → i = j)
    (hn : ¬ ‖T‖ ≤ 1/2) {x : H} (hx : x ≠ 0)
    (hs : dirichlet T x ≤ 15/2*r*‖x‖^2) (y : H) :
    ‖y-proj x y‖^2 ≤ 8*dirichlet T y + 20*r*‖y‖^2 := by
  classical
  haveI : FiniteDimensional ℂ H := Module.Finite.of_basis B.toBasis
  haveI : CompleteSpace H := FiniteDimensional.complete ℂ H
  have hex : ∃ i, 1-8/9*a ≤ b i ∧ b i ≤ 1 := by
    by_contra! hn'
    exact hn (symmetric_eigenbasis_norm_le B T ht b hT _ (by norm_num)
      (fun i => (hb i).resolve_right fun h => (hn' i h.1).not_ge h.2))
  obtain ⟨i,hi,hj⟩ := hex
  have hother (j) (hne : j ≠ i) : |b j| ≤ 1/2 :=
    (hb j).resolve_right fun h => hne (hu j i h.1 hi)
  exact near ht (B.norm_eq_one i) (hT i) hj
    (symmetric_eigenbasis_sub_lineProjection_norm_le B T ht b hT i _
      (by norm_num) (abs_le.mpr ⟨by linarith only [hr,hi],by linarith only [hj]⟩) hother)
    hx h₀ hs y

end
end MIPStar.Connes.Snap

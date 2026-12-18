module

public import Connes.ShortPole.Fourth

@[expose] public section
/-!
# Sharp polar links

The polar completion is the minimum-rank completion of Gao–Yu–Zhi.
Its missing mass and squared error together have a single budget.
Positivity of the shorter operator bounds the energy without a
triangle inequality on the two Dirichlet norms.
-/
namespace MIPStar.Connes.ShortPole

open ThomGame.Analysis Bands
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

abbrev Frame.scale (t : Frame m I) (i j : I) := max (mass (t.E i)) (mass (t.E j))

theorem Frame.pos (t : Frame m I) (i : I) : 0 < mass (t.E i) :=
  matrixProjection_trace_re_pos (t.projection i) (t.nonzero i)

theorem Frame.scale_pos (t : Frame m I) (i j : I) : 0 < t.scale i j :=
  (t.pos i).trans_le (le_max_left _ _)

variable {t : Frame m I} {i j : I} {X U : CMatrix m} {b r : ℝ}

theorem positivity (he : t.F X = (b:ℂ) • X) (U : CMatrix m) :
    matrixChannelEnergy t.F.toLinearMap U ≤ (1-b)*hsNorm U^2+b*hsNorm (U-X)^2 := by
  have h := t.positive (U-X)
  rw [map_sub,star_sub,sub_mul,mul_sub,mul_sub,normalizedTrace_sub,normalizedTrace_sub,
    normalizedTrace_sub,← t.pair X U,he] at h
  have hh : (normalizedTrace (star X * U)).re = (normalizedTrace (star U * X)).re := by
    have ha := hsNorm_sub_comm U X
    have hx := hsNorm_sub_sq U X
    rw [ha,hsNorm_sub_sq] at hx
    linarith only [hx]
  simp only [Complex.sub_re,star_smul,Complex.star_def,Complex.conj_ofReal,mul_smul_comm,
    smul_mul_assoc,normalizedTrace_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,normalizedTrace_gram,hh] at h
  rw [matrixChannelEnergy,hsNorm_sub_sq]
  change hsNorm U^2 - (normalizedTrace (star U * t.F U)).re ≤ _
  linarith only [h]

structure Link (t : Frame m I) (i j : I) (r : ℝ) where
  U : CMatrix m
  left : t.E i * U = U
  right : U * t.E j = U
  source : IsStarProjection (star U * U)
  target : IsStarProjection (U * star U)
  initial : star U * U ≤ t.E j
  final : U * star U ≤ t.E i
  full : (1-2*r)*t.scale i j ≤ hsNorm U^2
  norm : matrixOpNorm U ≤ 1
  energy : matrixChannelEnergy t.F.toLinearMap U ≤ 3*r*t.scale i j

theorem completion (hl : t.E i*X = X) (hr : X*t.E j = X)
    (hm : hsNorm X^2 = t.scale i j) (he : t.F X = (b:ℂ) • X)
    (hh : 1-8/9*r ≤ b) (h₀ : 0 ≤ r) (hs : r ≤ 1/32) :
    ∃ u : Link t i j r, hsNorm (u.U - X)^2 ≤ 2*r*t.scale i j := by
  have hq := sharp_fourth hl hr hm he hh h₀ hs
  obtain ⟨U,hUl,hUr,hUi,hUf,hUj,hUi',_,_,hUX,hUn⟩ :=
    exists_matrixPolar_min_rank_completion _ _ X (t.projection i) (t.projection j) hl hr
  have hn : hsNorm U^2 ≤ t.scale i j := by
    rw [← gram]
    exact (mass_mono hUj).trans (le_max_right _ _)
  have hd := matrixPolarCompletion_fourth_distance X U hUi hUX
  rw [← matrixProjection_trace_eq_rank hUi,← show mass (star U*U) =
      (normalizedTrace (star U * U)).re from rfl,gram,hm] at hd
  rw [hm] at hq
  have hd' : hsNorm (U-X)^2 ≤ 2*r*t.scale i j := by linarith only [hd,hq,hn]
  have hf : (1-2*r)*t.scale i j ≤ hsNorm U^2 := by
    linarith only [hd,hq,sq_nonneg (hsNorm (U-X))]
  have hX : X ≠ 0 := by
    intro h
    rw [h,hsNorm_zero] at hm
    linarith only [hm,t.scale_pos i j]
  have hle := (le_abs_self b).trans
    (matrixUCP_real_eigenvalue_abs_le_one t.F t.one t.trace b X hX he)
  refine ⟨⟨U,hUl,hUr,hUi,hUf,hUj,hUi',hf,hUn,?_⟩,hd'⟩
  have ha := mul_le_mul (show 1-b ≤ r by linarith only [hh,h₀]) hn (sq_nonneg _) h₀
  have hb := mul_le_of_le_one_left (sq_nonneg (hsNorm (U-X))) hle
  linarith only [positivity he U,ha,hb,hd']

theorem Link.small (u : Link t i j r) : hsNorm u.U^2 ≤ mass (t.E j) := by
  rw [← gram]
  exact mass_mono u.initial

theorem Link.other (u : Link t i j r) : hsNorm u.U^2 ≤ mass (t.E i) := by
  rw [← gram,exchange]
  exact mass_mono u.final

theorem Link.first (u : Link t i j r) (hs : r ≤ 1/32) :
    (1-2*r)*mass (t.E j) ≤ mass (star u.U * u.U) := by
  rw [gram]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith only [hs])).trans u.full

theorem Link.last (u : Link t i j r) (hs : r ≤ 1/32) :
    (1-2*r)*mass (t.E i) ≤ mass (u.U * star u.U) := by
  rw [exchange,gram]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith only [hs])).trans u.full

theorem Link.scaled (u : Link t i j r) (h₀ : 0 ≤ r) (hs : r ≤ 1/32) :
    matrixChannelEnergy t.F.toLinearMap u.U ≤ 16/5*r*hsNorm u.U^2 := by
  apply u.energy.trans
  have h : 3 ≤ 16/5*(1-2*r) := by linarith only [hs]
  linarith only [mul_le_mul_of_nonneg_left u.full h₀,mul_le_mul_of_nonneg_right h
    (mul_nonneg h₀ (t.scale_pos i j).le)]

end
end MIPStar.Connes.ShortPole

module

public import scratch.connes.Refine.Scaled
public import scratch.connes.Refine.Round

/-!
# A common positive upper bound for five successive corrections

Starting with a projection p, at each step take a cut of F(q) between
one third and two thirds. All possible inputs of step j are bounded
by p + 3 F(p) + ⋯ + 3^j F^j(p). For any orthogonal family of starting
projections, the sum of the upper bounds through j = 4 is at most
121 I. The choices of intermediate thresholds may depend on p.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open AltPort Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {ι : Type*} [Fintype ι] {p q : CMatrix d}

noncomputable def factor : ℕ → ℝ
  | 0 => 1
  | j+1 => 1 + 3 * factor j

noncomputable def envelope (c : Channel U v) (p : CMatrix d) : ℕ → CMatrix d
  | 0 => p
  | j+1 => p + (3:ℝ) • c.F (envelope c p j)

variable (c : Channel U v)

theorem mono (hle : p ≤ q) : c.F p ≤ c.F q := by
  have ho := c.pos _ (sub_nonneg.mpr hle)
  rwa [map_sub, sub_nonneg] at ho

theorem envelope_mono (hp : 0 ≤ p) : Monotone (envelope c p) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero =>
    rw [envelope, envelope]
    exact le_add_of_nonneg_right (smul_nonneg (by norm_num) (c.pos _ hp))
  | succ j ih =>
    change p + (3:ℝ) • c.F (envelope c p j) ≤ p + (3:ℝ) • c.F (envelope c p (j+1))
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (mono c ih) (by norm_num))

theorem envelope_step (hp : 0 ≤ p) (hq : 0 ≤ q) {j : ℕ} (hqj : q ≤ envelope c p j)
    {s : ℝ} (hs : (1:ℝ)/3 ≤ s) :
    matrixSpectralCut (c.F q) s ≤ envelope c p (j+1) := by
  have ht := matrixSpectralCut_le_scaled (c.pos _ hq) (lt_of_lt_of_le (by norm_num) hs)
  have hr : s⁻¹ ≤ 3 := by
    have hh := one_div_le_one_div_of_le (by norm_num) hs
    norm_num [one_div] at hh
    exact hh
  rw [envelope]
  exact ht.trans ((smul_le_smul_of_nonneg_right hr (c.pos _ hq)).trans
    ((smul_le_smul_of_nonneg_left (mono c hqj) (by norm_num)).trans
      (le_add_of_nonneg_left hp)))

theorem sum_envelope (P : ι → CMatrix d) (hs : (∑ i, P i) ≤ 1) (j : ℕ) :
    (∑ i, envelope c (P i) j) ≤ factor j • (1 : CMatrix d) := by
  induction j with
  | zero => simpa only [envelope, factor, one_smul] using hs
  | succ j ih =>
    simp only [envelope, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum]
    have hm := mono c ih
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, c.unital] at hm
    rw [factor, add_smul, one_smul, mul_smul]
    exact add_le_add hs (smul_le_smul_of_nonneg_left hm (by norm_num))

theorem sum_inputs (P Q : ι → CMatrix d) (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise (fun i j => P i * P j = 0))
    (hq : ∀ i, Q i ≤ envelope c (P i) 4) : (∑ i, Q i) ≤ (121:ℝ) • (1 : CMatrix d) := by
  have he := sum_envelope c P (matrixOrthogonalSum_projection P hP horth).le_one 4
  rw [show factor 4 = 121 by norm_num [factor]] at he
  exact (Finset.sum_le_sum fun i _ => hq i).trans he

variable [NeZero d] [DecidableEq ι]

theorem map_bounds (Q : ι → CMatrix d) (hp : ∀ i, 0 ≤ Q i) {r : ℝ} (hr : 0 < r)
    (hq : (∑ i, Q i) ≤ r • (1 : CMatrix d)) :
    (∑ i, matrixCoordinateEnergy U (c.F (Q i))) ≤ (r*v)^2 ∧
    (∑ i, hsNorm (c.F (Q i) - Q i)^2) ≤
      2*1024^2 * (∑ i, matrixCoordinateEnergy U (Q i)) + 2*(r*v)^2 := by
  let X := fun i => r⁻¹ • Q i
  have hX : (∑ i, X i) ≤ 1 := by
    have ht := smul_le_smul_of_nonneg_left hq (inv_nonneg.mpr hr.le)
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, Finset.smul_sum] at ht
    exact ht
  have hpos (i : ι) : 0 ≤ X i := smul_nonneg (inv_nonneg.mpr hr.le) (hp i)
  have he := (SmoothCover.smooth_effects U c.F c.defect X hpos hX).1
  have hd := c.distance_sum X hpos hX
  have hf (i : ι) : c.F (X i) = r⁻¹ • c.F (Q i) := by
    unfold X
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hh (i : ι) : hsNorm (X i - c.F (X i)) =
      r⁻¹ * hsNorm (c.F (Q i) - Q i) := by
    rw [hsNorm_sub_comm, hf]
    unfold X
    rw [← smul_sub, hsNorm_real_smul, abs_of_pos (inv_pos.mpr hr)]
  simp only [hf, energy_scale U (inv_pos.mpr hr), ← Finset.mul_sum] at he
  simp only [hh, X, energy_scale U (inv_pos.mpr hr), mul_pow, ← Finset.mul_sum] at hd
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hr))
    refine he.trans_eq ?_
    field_simp
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hr))
  refine hd.trans_eq ?_
  field_simp

end MIPStar.Connes.FineCut

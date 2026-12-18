module

public import Connes.FreshGap.Retrieval
public import Connes.TallGap.Control

@[expose] public section
/-!
# Costs at three successive powers of the smoother

The three displacements at FX, JX and J²X are all forward
idempotence errors. Their linear estimates have the same total
mass by unitality of F and its trace adjoint T.
-/
namespace MIPStar.Connes.FreshGap

open ThomGame.Analysis Gauge
open Refine (Channel)
open TallGap (Tuned)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν} {X : CMatrix d}
variable (p : Tuned c) (r : HalfStack.Stage s j a e)

noncomputable def step : CMatrix d →ₗ[ℝ] ℝ :=
  p.w.penalty.comp (c.T.restrictScalars ℝ)

theorem step_apply (X : CMatrix d) : step p X = p.w.penalty (c.T X) := rfl

theorem step_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ step p X :=
  p.w.penalty_pos _ (c.pos' _ hx)

theorem middle_sq (hx : 0 ≤ X) :
    middle c X ^ 2 ≤ (1/2:ℝ)^34 * hsNorm X^2 + step p (X*X) := by
  have ht := (reverse c).kadison hx.isSelfAdjoint
  have hn := (reverse c).hs hx.isSelfAdjoint
  exact (p.w.idempotence (c.pos' _ hx)).trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hsNorm_nonneg _) hn 2) (by norm_num)) (mono p.w.penalty_pos ht))

noncomputable def cost : CMatrix d →ₗ[ℝ] ℝ :=
  p.q + (2688:ℝ) • p.w.penalty + (5376:ℝ) • step p + (18816:ℝ) • p.w.drift

theorem cost_apply (X : CMatrix d) : cost p X =
    p.q X + 2688*p.w.penalty X + 5376*step p X + 18816*p.w.drift X := rfl

theorem cost_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ cost p X :=
  add_nonneg (add_nonneg (add_nonneg (p.pos X hx)
    (mul_nonneg (by norm_num) (p.w.penalty_pos X hx)))
    (mul_nonneg (by norm_num) (step_pos p X hx)))
    (mul_nonneg (by norm_num) (p.w.drift_pos X hx))

theorem cost_mass : cost p 1 ≤ 27264*2^38*β^2 := by
  rw [cost_apply,step_apply,p.w.drift_apply,c.symm_one,c.unital',p.w.penalty_apply,c.unital]
  linarith only [p.mass,p.w.massA,p.w.massD,sq_nonneg β]

noncomputable def bill (i : Fin n) : CMatrix d →ₗ[ℝ] ℝ :=
  (1/73728:ℝ) • (cost p + (2^54:ℝ) • p.w.probe.comp ((r.back i).restrictScalars ℝ))

theorem bill_apply (i : Fin n) (X : CMatrix d) :
    bill p r i X = 1/73728*(p.q X + 2688*p.w.penalty X + 5376*step p X +
      18816*p.w.drift X + 2^54 * p.w.probe (r.back i X)) := rfl

theorem bill_pos (i : Fin n) (X : CMatrix d) (hx : 0 ≤ X) :
    0 ≤ bill p r i X :=
  mul_nonneg (by norm_num) (add_nonneg (cost_pos p X hx)
    (mul_nonneg (by norm_num) (p.w.probe_pos _ (r.positive i hx))))

theorem bill_mass (hg : 0 < γ) (hj : j ≤ 7) :
    (∑ i, bill p r i (r.P i)) ≤ 2^39 * (γ⁻¹ * β^2) := by
  have h₀ := mono (cost_pos p) (r.row hj hg)
  have h₂ := mono p.w.probe_pos s.bound
  rw [map_smul,smul_eq_mul] at h₀ h₂
  have h₃ := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => mono p.w.probe_pos (r.inside i (r.proj i).le_one)
  have hm : p.w.probe 1 ≤ 16/5 * β^2 := by
    rw [p.w.probe_apply,c.unital']
    exact p.w.massD
  have h₅ := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 9/16*γ⁻¹ by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (cost_mass p) (inv_nonneg.mpr hg.le)
  have eq (i : Fin n) : bill p r i (r.P i) =
      1/73728*(cost p (r.P i) + 2^54*p.w.probe (r.back i (r.P i))) := rfl
  simp only [eq,Finset.sum_add_distrib,←Finset.mul_sum,←map_sum] at h₃ ⊢
  linarith only [h₀,h₂,h₃,h₅,h₆,mul_nonneg (inv_nonneg.mpr hg.le) (sq_nonneg β)]

end MIPStar.Connes.FreshGap

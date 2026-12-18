module

public import Connes.Gauge.Control
public import Connes.Ramp.Test

/-! Linear bounds for all three errors entering a transported test. -/

@[expose] public section
namespace MIPStar.Connes.Gauge.Control

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {X p : CMatrix d} (w : Control c)

noncomputable def noise : CMatrix d →ₗ[ℝ] ℝ := w.A + (2^17:ℝ) • w.penalty
noncomputable def drift : CMatrix d →ₗ[ℝ] ℝ :=
  w.penalty.comp ((c.T.comp c.symm).restrictScalars ℝ)
noncomputable def probe : CMatrix d →ₗ[ℝ] ℝ := w.D.comp (c.T.restrictScalars ℝ)

theorem noise_apply (X : CMatrix d) : w.noise X = w.A X + 2^17*w.penalty X := rfl
theorem drift_apply (X : CMatrix d) : w.drift X = w.penalty (c.T (c.symm X)) := rfl
theorem probe_apply (X : CMatrix d) : w.probe X = w.D (c.T X) := rfl

theorem noise_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ w.noise X :=
  add_nonneg (w.posA X hx) (mul_nonneg (by norm_num) (w.penalty_pos X hx))

theorem drift_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ w.drift X :=
  w.penalty_pos _ (c.pos' _ (c.symm_pos hx))

theorem probe_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ w.probe X :=
  w.posD _ (c.pos' _ hx)

theorem noise_mass : w.noise 1 ≤ 2^57*β^2 := by
  rw [noise_apply]
  linarith only [w.massA,w.penalty_mass,sq_nonneg β]

theorem drift_mass : w.drift 1 ≤ 2^39*β^2 := by
  rw [drift_apply,c.symm_one,c.unital']
  exact w.penalty_mass

theorem probe_mass : w.probe 1 ≤ 4*β^2 := by
  rw [probe_apply,c.unital']
  linarith only [w.massD,sq_nonneg β]

theorem effect {L : CMatrix d →ₗ[ℝ] ℝ} (hl : ∀ X, 0 ≤ X → 0 ≤ L X)
    (hx : 0 ≤ X) (hu : X ≤ 1) : L (X*X) ≤ L X :=
  mono hl (FineCut.contract_square hx hu)

theorem probe_test (hx : 0 ≤ X) (hu : X ≤ 1) :
    matrixCoordinateEnergy U (c.symm X) ≤ w.probe X := by
  have hm := c.pos' _ (sub_nonneg.mpr hu)
  rw [map_sub,c.unital',sub_nonneg] at hm
  exact (w.energy _ (c.pos' X hx)).trans (effect w.posD (c.pos' X hx) hm)

theorem variance [NeZero d] (hx : 0 ≤ X) :
    c.variance X ≤ 2^22*matrixCoordinateEnergy U X +
      3*(1/2:ℝ)^17*hsNorm X^2 + w.noise (X*X) := by
  rw [noise_apply]
  linarith only [c.variance_le hx,w.near X hx,w.idempotence hx,
    sq_nonneg (hsNorm X - 2^17*hsNorm (c.F X-c.F (c.F X))),sq_nonneg (hsNorm X)]

end MIPStar.Connes.Gauge.Control

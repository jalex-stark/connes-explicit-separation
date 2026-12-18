module

public import Connes.Gauge.Estimate

/-! Uniform linear charges for energy, displacement and idempotence. -/

@[expose] public section
namespace MIPStar.Connes.Gauge

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {X Y : CMatrix d}

/-- A positive functional specified by a finite matrix. -/
noncomputable def fee (D : CMatrix d) : CMatrix d →ₗ[ℝ] ℝ where
  toFun X := (normalizedTrace (D*X)).re
  map_add' X Y := by rw [mul_add,normalizedTrace_add,Complex.add_re]
  map_smul' r X := by rw [mul_smul_comm,normalizedTrace_real_smul]; rfl

structure Control (c : Channel U β) where
  A : CMatrix d →ₗ[ℝ] ℝ
  D : CMatrix d →ₗ[ℝ] ℝ
  posA : ∀ X, 0 ≤ X → 0 ≤ A X
  posD : ∀ X, 0 ≤ X → 0 ≤ D X
  massA : A 1 ≤ 2^38*β^2
  massD : D 1 ≤ 16/5*β^2
  near : ∀ X, 0 ≤ X → hsNorm (X-c.F X)^2 ≤
    2^22 * matrixCoordinateEnergy U X + (1/2:ℝ)^34 * hsNorm X^2 + A (X*X)
  energy : ∀ X, 0 ≤ X → matrixCoordinateEnergy U (c.F X) ≤ D (X*X)

theorem cost [NeZero d] [NeZero h] (c : Channel U β) (hb : 0 < β) :
    Nonempty (Control c) := by
  obtain ⟨A,ha,hma,hea⟩ := Charge.separate (error_family c) (by positivity)
  obtain ⟨D,hd,hmd,hed⟩ := Charge.separate (energy_family c) (by positivity)
  refine ⟨⟨fee A,fee D,fun X hX => (Complex.nonneg_iff.mp
    (normalizedTrace_mul_nonneg A X ha hX)).1,fun X hX => (Complex.nonneg_iff.mp
    (normalizedTrace_mul_nonneg D X hd hX)).1,?_,?_,?_,hed⟩⟩
  · change (normalizedTrace (A*1)).re ≤ _
    rwa [mul_one]
  · change (normalizedTrace (D*1)).re ≤ _
    rwa [mul_one]
  · intro X hx
    have he := hea X hx
    unfold error at he
    change _ ≤ _ + (normalizedTrace (A*(X*X))).re
    linarith only [he]

theorem mono {D : CMatrix d →ₗ[ℝ] ℝ} (h : ∀ X, 0 ≤ X → 0 ≤ D X)
    (hxy : X ≤ Y) : D X ≤ D Y := by
  have hh := h _ (sub_nonneg.mpr hxy)
  rwa [map_sub,sub_nonneg] at hh

namespace Control
variable (w : Control c)

noncomputable def penalty : CMatrix d →ₗ[ℝ] ℝ :=
  (2^22:ℝ) • w.D + w.A.comp (c.F.restrictScalars ℝ)

theorem penalty_apply (X : CMatrix d) :
    w.penalty X = 2^22*w.D X + w.A (c.F X) := rfl

theorem penalty_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ w.penalty X := by
  rw [penalty_apply]
  exact add_nonneg (mul_nonneg (by norm_num) (w.posD X hx)) (w.posA _ (c.pos X hx))

theorem penalty_mass : w.penalty 1 ≤ 2^39 * β^2 := by
  rw [penalty_apply,c.unital]
  linarith only [w.massA,w.massD,sq_nonneg β]

theorem idempotence (hx : 0 ≤ X) :
    hsNorm (c.F X-c.F (c.F X))^2 ≤ (1/2:ℝ)^34 * hsNorm X^2 + w.penalty (X*X) := by
  have hh := pow_le_pow_left₀ (hsNorm_nonneg _) ((forward c).hs hx.isSelfAdjoint) 2
  have he := mono w.posA ((forward c).kadison hx.isSelfAdjoint)
  rw [penalty_apply]
  linarith only [w.near _ (c.pos X hx),w.energy X hx,hh,he]

end Control
end MIPStar.Connes.Gauge

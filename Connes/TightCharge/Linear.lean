module

public import Connes.Permit.Linear
public import Connes.Layered.Envelope
public import Connes.Charge.Positive

@[expose] public section
/-!
# A density majorizing all image energies for one input

Each correction in a four-step repair tests a projection below
the same third envelope. Pull the global energy functional back
through this positive linear envelope. Only the initial projection
needs to be tested against the resulting density.
-/
namespace MIPStar.Connes.TightCharge

open ThomGame.Analysis Refine
open Layered (envelope envelope_mono sum_envelope factor)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}

open Permit (expand apply_expand)

theorem marker [NeZero d] [NeZero h] (c : Channel U v) (hv : 0 < v) :
    ∃ A : CMatrix d, 0 ≤ A ∧ (normalizedTrace A).re ≤ 15 * (16/5*v^2) ∧
      ∀ p q : CMatrix d, IsStarProjection p → IsStarProjection q → q ≤ envelope c p 3 →
        matrixCoordinateEnergy U (c.F q) ≤ (normalizedTrace (A*p)).re := by
  obtain ⟨w⟩ := Gauge.cost c hv
  have he : ∀ X, 0 ≤ X → 0 ≤ (w.D.comp (expand c 3)) X := by
    intro X hx
    apply w.posD
    rw [apply_expand]
    exact hx.trans (envelope_mono c hx (Nat.zero_le 3))
  obtain ⟨A,ha,hA⟩ := Charge.positive _ he
  refine ⟨A,ha,?_,?_⟩
  · have ht := hA 1 (IsStarProjection.one (R := CMatrix d)).isSelfAdjoint
    rw [mul_one,LinearMap.comp_apply,apply_expand] at ht
    have hb := sum_envelope c (fun _ : Unit => (1:CMatrix d)) (by simp) 3
    rw [Fintype.sum_unique,show factor 3 = 15 by norm_num [factor]] at hb
    refine ht.le.trans ((Gauge.mono w.posD hb).trans ?_)
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left w.massD (by norm_num)
  intro p q hp hq hle
  rw [hA p hp.isSelfAdjoint, LinearMap.comp_apply, apply_expand]
  have hh := w.energy q hq.nonneg
  rw [hq.isIdempotentElem.eq] at hh
  exact hh.trans (Gauge.mono w.posD hle)

end MIPStar.Connes.TightCharge

module

public import Connes.Ramp.Parameters
public import Connes.Moment.Channel
public import Connes.Survey.Marker

/-! The first round uses J both ways. Later rounds use F forwards
and its trace adjoint T backwards. -/

@[expose] public section
namespace MIPStar.Connes.Ramp

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}

structure Dual (U : Fin h → UnitaryMatrix d) (β : ℝ) where
  up : CMatrix d →ₗ[ℂ] CMatrix d
  down : CMatrix d →ₗ[ℂ] CMatrix d
  up_pos : ∀ {X}, 0 ≤ X → 0 ≤ up X
  down_pos : ∀ {X}, 0 ≤ X → 0 ≤ down X
  up_one : up 1 = 1
  down_one : down 1 = 1
  up_trace : ∀ X, normalizedTrace (up X) = normalizedTrace X
  down_trace : ∀ X, normalizedTrace (down X) = normalizedTrace X
  pairing : ∀ X Y, normalizedTrace (X * down Y) = normalizedTrace (up X * Y)
  energy : ∀ {n : ℕ} {γ : ℝ} (P : Fin n → CMatrix d), (∀ i, IsStarProjection (P i)) →
    0 < γ → (∑ i, P i) ≤ γ⁻¹ • (1 : CMatrix d) →
    (∑ i, matrixCoordinateEnergy U (up (P i))) ≤ image γ β

namespace Dual

variable (g : Dual U β) {X Y : CMatrix d}

theorem mono (h : X ≤ Y) : g.up X ≤ g.up Y := by
  have hh := g.up_pos (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at hh

theorem up_le (h : X ≤ 1) : g.up X ≤ 1 :=
  (g.mono h).trans g.up_one.le

theorem down_le (h : X ≤ 1) : g.down X ≤ 1 := by
  have hh := g.down_pos (sub_nonneg.mpr h)
  rwa [map_sub,g.down_one,sub_nonneg] at hh

end Dual

variable [NeZero d] [NeZero h]

noncomputable def symmetric (c : Channel U β) : Dual U β where
  up := c.symm
  down := c.symm
  up_pos := c.symm_pos
  down_pos := c.symm_pos
  up_one := c.symm_one
  down_one := c.symm_one
  up_trace := c.symm_trace
  down_trace := c.symm_trace
  pairing X Y := (c.symm_flip X Y).trans (normalizedTrace_mul_comm _ _)
  energy P hP hg hs := Moment.symmetric c P (fun i => (hP i).nonneg) (fun i => (hP i).le_one)
    (inv_pos.mpr hg) hs

noncomputable def direct (c : Channel U β) : Dual U β where
  up := c.F
  down := c.T
  up_pos := fun {_} h => c.pos _ h
  down_pos := fun {_} h => c.pos' _ h
  up_one := c.unital
  down_one := c.unital'
  up_trace := c.trace
  down_trace := c.trace'
  pairing X Y := by rw [normalizedTrace_mul_comm X, ← c.pairing,normalizedTrace_mul_comm Y]
  energy P hP hg hs := Moment.effects c P (fun i => (hP i).nonneg) (fun i => (hP i).le_one)
    (inv_pos.mpr hg) hs

end MIPStar.Connes.Ramp

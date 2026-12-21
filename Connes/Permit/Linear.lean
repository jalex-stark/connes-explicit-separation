import Connes.Gauge.Control
import Connes.Layered.Envelope
import Connes.Charge.Positive

/-!
# A density majorizing all image energies for one input

Each correction in a six-step repair tests a projection below
the same fifth envelope. Pull the global energy functional back
through this positive linear envelope. Only the initial projection
needs to be tested against the resulting density.
-/
namespace MIPStar.Connes.Permit

open AltPort Refine
open Layered (envelope envelope_mono sum_envelope factor)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}

noncomputable def expand (c : Channel U v) : ℕ → CMatrix d →ₗ[ℝ] CMatrix d
  | 0 => LinearMap.id
  | j+1 => LinearMap.id + (2:ℝ) • ((c.F.restrictScalars ℝ).comp (expand c j))

theorem apply_expand (c : Channel U v) (j : ℕ) (p : CMatrix d) :
    expand c j p = envelope c p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change p + (2:ℝ) • c.F (expand c j p) = _
    rw [ih,envelope]

end MIPStar.Connes.Permit

module

public import Connes.SchurCut.Launch
public import Connes.SlopeCut.Matrix

@[expose] public section
/-! The sum of widths controls growth through the adjoint relation. -/
namespace MIPStar.Connes.SchurCut
open ThomGame.Analysis Ramp
open HighStart (Stage)
open SlopeCut (advance)
open OnePull (propagate)
open Refine (Channel)
open Aperture (Seed)
open Climb (imageBound row)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
variable {β M e m u γ ν ρ C a : ℝ} {c : Channel U β} {s : Seed c n γ 3}

theorem stages (f : Pulse.Profile c) (s : Seed c n γ 3) (t : Reserve s ν ρ)
    (hg : 0 < γ) (p : Path γ β ν ρ j M e C) : Nonempty (Stage s j M e C) := by
  induction p with
  | first b => exact launch s t hg b
  | step _ b ht ih => exact advance f (Classical.choice ih) hg b ht

end MIPStar.Connes.SchurCut

import Connes.SlopeCut.Path
import Deprecated.Connes.HighStart.Path

/-! Declarations formerly in `Connes.SlopeCut.Path` that no main theorem uses. -/

/-! Explicit data for an initial cut paid for by the shared marker,
followed by forward cuts at a fixed final growth bound. -/
namespace MIPStar.Connes.SlopeCut
open AltPort Ramp
open Climb (imageBound row)

open HighStart (Launch)

inductive Path (γ β ν ρ : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | first {m e q} (b : Launch γ β ν ρ m e q) : Path γ β ν ρ 0 m e (5/2*γ+5*q)
  | step {j M e C m u z} (p : Path γ β ν ρ j M e C) (b : Step γ β e m u z)
      (h : 1 ≤ (1-2*(M+m))*growth 7) : Path γ β ν ρ (j+1) (M+m) u (C+z)

end MIPStar.Connes.SlopeCut

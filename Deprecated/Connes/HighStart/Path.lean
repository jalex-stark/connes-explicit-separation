import Connes.HighStart.Path
import Deprecated.Connes.Refine.Reconstruct
import Deprecated.Connes.CommonCut.Excess
import Deprecated.Connes.CommonCut.Reserve
import Deprecated.Connes.TallGap.Amount
import Deprecated.Connes.ThermalReady
import Deprecated.Connes.HalfStack.Dimension
import Deprecated.Connes.ResetMain

/-! Declarations formerly in `Connes.HighStart.Path` that no main theorem uses. -/

/-! Explicit data for an initial cut paid for by the shared marker,
followed by forward cuts at a fixed final growth bound. -/
namespace MIPStar.Connes.HighStart
open AltPort Ramp
open Climb (imageBound row)

structure Step (γ β e m u z : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ 1/4
  next : 0 ≤ u
  coverage : 2*Pulse.activeBudget e (imageBound γ β) (row γ*β) ≤ z*m
  spectral : Pulse.activeBudget e (imageBound γ β) (row γ*β) / m * imageBound γ β ≤ (u*m)^2

inductive Path (γ β ν ρ : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | first {m e q} (b : Launch γ β ν ρ m e q) : Path γ β ν ρ 0 m e (5/2*γ+5*q)
  | step {j M e C m u z} (p : Path γ β ν ρ j M e C) (b : Step γ β e m u z)
      (h : 1 ≤ (1-2*(M+m))*growth 7) : Path γ β ν ρ (j+1) (M+m) u (C+z)

end MIPStar.Connes.HighStart

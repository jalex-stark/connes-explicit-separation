module

public import Connes.HighStart.Path

@[expose] public section
/-! Explicit data for an initial cut paid for by the shared marker,
followed by forward cuts at a fixed final growth bound. -/
namespace MIPStar.Connes.SlopeCut
open ThomGame.Analysis Ramp
open Climb (imageBound row)

open HighStart (Launch)

structure Step (γ β e m u z : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ 1/32
  next : 0 ≤ u
  coverage : 16*Pulse.activeBudget e (imageBound γ β) (row γ*β) ≤ z*m
  spectral : Pulse.activeBudget e (imageBound γ β) (row γ*β) * imageBound γ β ≤ 6*m^3*u^2

inductive Path (γ β ν ρ : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | first {m e q} (b : Launch γ β ν ρ m e q) : Path γ β ν ρ 0 m e (5/2*γ+5*q)
  | step {j M e C m u z} (p : Path γ β ν ρ j M e C) (b : Step γ β e m u z)
      (h : 1 ≤ (1-2*(M+m))*growth 7) : Path γ β ν ρ (j+1) (M+m) u (C+z)

end MIPStar.Connes.SlopeCut

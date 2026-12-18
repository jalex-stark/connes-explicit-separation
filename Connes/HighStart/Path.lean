module

public import Connes.HighStart.Stage

@[expose] public section
/-! Explicit data for an initial cut paid for by the shared marker,
followed by forward cuts at a fixed final growth bound. -/
namespace MIPStar.Connes.HighStart
open ThomGame.Analysis Ramp
open Climb (imageBound row)

structure Launch (γ β ν ρ m e q : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ 1/4
  budget : 0 ≤ e
  coarea : (11/4/(2*(1-2*m))) * ((9/16*γ⁻¹)*β)^2 ≤ (e*m)^2
  coverage : 4*ν+2^26*ρ ≤ CommonCut.w*(m*q)
  growth : 1 ≤ (1-2*m)*growth 7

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

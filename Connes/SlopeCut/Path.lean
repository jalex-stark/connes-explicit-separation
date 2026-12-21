import Connes.HighStart.Path

/-! Explicit data for an initial cut paid for by the shared marker,
followed by forward cuts at a fixed final growth bound. -/
namespace MIPStar.Connes.SlopeCut
open AltPort Ramp
open Climb (imageBound row)

open HighStart (Launch)

structure Step (γ β e m u z : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ 1/32
  next : 0 ≤ u
  coverage : 16*Pulse.activeBudget e (imageBound γ β) (row γ*β) ≤ z*m
  spectral : Pulse.activeBudget e (imageBound γ β) (row γ*β) * imageBound γ β ≤ 6*m^3*u^2

end MIPStar.Connes.SlopeCut

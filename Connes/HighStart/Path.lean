import Connes.HighStart.Stage

/-! Explicit data for an initial cut paid for by the shared marker,
followed by forward cuts at a fixed final growth bound. -/
namespace MIPStar.Connes.HighStart
open AltPort Ramp
open Climb (imageBound row)

structure Launch (γ β ν ρ m e q : ℝ) : Prop where
  pos : 0 < m
  edge : m ≤ 1/4
  budget : 0 ≤ e
  coarea : (11/4/(2*(1-2*m))) * ((9/16*γ⁻¹)*β)^2 ≤ (e*m)^2
  coverage : 4*ν+2^26*ρ ≤ CommonCut.w*(m*q)
  growth : 1 ≤ (1-2*m)*growth 7

end MIPStar.Connes.HighStart

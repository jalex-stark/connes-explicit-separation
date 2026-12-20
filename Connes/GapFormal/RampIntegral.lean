import Connes.GapFormal.RampPrimitive

/-! costscaleprice.tex eq:scalederivative, integrated trace gain relative
to a continuous weighted majorant of the retained penalty. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable (h : ∀ z, 0 ≤ G z) {p q : ℝ → ℝ}

open intervalIntegral

/-- The averaged cutoff path on [0,1], with Z the averaged spectral indicator. Neither a
continuous eigenbasis nor a commuting path is needed (eq:scalederivative). -/
structure Path (G Z : ℝ → Op ι) : Prop where
  cont : Continuous G
  weighted : Continuous (fun u => volumeWeight u • G u)
  radial : Continuous (fun u => radius u • G u)
  pos : ∀ u, 0 ≤ G u
  le : ∀ u, 0 ≤ u → G u ≤ 1
  hard : ∀ u, 0 ≤ Z u
  deriv : ∀ u ∈ Ioo (0:ℝ) 1,
    HasDerivWithinAt G (speed u • (G u - Z u)) (Ioi u) u

/-- Integrate the trace comparison for the cutoff using right derivatives at the knots
(eq:scalederivative). -/
theorem integrate {Z : ℝ → Op ι} (m : Path G Z) (φ : ℝ → ℝ)
    (c : Continuous (fun u => volumeWeight u * φ u))
    (r : ∀ u ∈ Ioo (0:ℝ) 1, φ u ≤ score (G u) - reward (m.pos u)) :
    (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 := by
  have k := scale_certificate
  have d := boundary_cont m.pos m.cont m.radial k.poly
  apply le_trans _ (boundary_zero m.pos prim).le
  refine integral_le_sub_of_hasDeriv_right_of_le zero_le_one d.continuousOn
    (fun x hx => boundary_diff m.pos Z (m.deriv x hx) hx.1 hx.2 k.poly)
    c.continuousOn.integrableOn_Icc ?_
  intro u hu
  exact mul_le_mul_of_nonneg_left ((r u hu).trans
    (compare (m.pos u) k (m.le u hu.1.le) (m.hard u)))
    (weight_nn (Ioo_subset_Icc_self hu))

#print axioms integrate
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice

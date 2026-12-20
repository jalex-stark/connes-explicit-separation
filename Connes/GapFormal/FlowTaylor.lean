import Connes.GapFormal.FlowCouple

/-! costreuse.tex / costrest.tex. One-sided trace Taylor estimates,
without commutation or differentiable eigenvectors. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)


include b
/-- Lift the lower quadratic bound on the clipped cubic to a trace inequality (sec:reuse). -/
lemma clipped_trace {r : ℝ} (h : 0 ≤ r) (c : X ≤ r • (1:Op ι)) (d : Y ≤ r • (1:Op ι)) :
    spectral clipped X - tr (fc a demand*(Y-X)) - r*sqF (Y-X) ≤ spectral clipped Y := by
  have e := couple_mono a b
    (f := fun x y => clipped x - demand x*(y-x) - r*(y-x)^2)
    (g := fun _ y => clipped y)
    (fun i j => clipped_lower h (eig_ceiling a c i) (eig_ceiling b d j))
  rwa [couple_sub,couple_sub,couple_l,couple_step,couple_scale,couple_dist,couple_r] at e

/-- Bound the change of the deficit trace by its tangent and squared distance (sec:reuse). -/
lemma deficit_trace :
    spectral deficit Y ≤ spectral deficit X -
      2*tr (fc a shortfall*(Y-X)) + sqF (Y-X) := by
  have e := couple_mono a b
    (f := fun _ y => deficit y)
    (g := fun x y => deficit x - 2*(shortfall x*(y-x)) + (y-x)^2)
    (fun i j => by dsimp only; rw [← mul_assoc]; exact deficit_upper _ _)
  rwa [couple_add,couple_sub,couple_l,couple_scale,couple_step,couple_dist,couple_r] at e

/-- Use the lower tangent bound for the deficit trace (sec:reuse). -/
lemma deficit_tangent :
    spectral deficit X - 2*tr (fc a shortfall*(Y-X)) ≤ spectral deficit Y := by
  have e := couple_mono a b
    (f := fun x y => deficit x - 2*(shortfall x*(y-x)))
    (g := fun _ y => deficit y)
    (fun i j => by dsimp only; rw [← mul_assoc]; exact deficit_lower _ _)
  rwa [couple_sub,couple_l,couple_scale,couple_step,couple_r] at e

#print axioms clipped_trace
#print axioms deficit_trace
#print axioms deficit_tangent
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice

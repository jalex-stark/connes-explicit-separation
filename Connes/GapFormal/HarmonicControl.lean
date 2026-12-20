import Connes.GapFormal.HarmonicDrift

/-! costweighted.tex eq:deduct. Joint and marginal estimates for the full scan. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


variable (k : Book Q h S)
include k

/-- Bound the two integrated conditional costs separately by the variance trace (eq:deduct). -/
theorem separate :
    Q.avg (intra Q h S) ≤ 4*tr (C₁*H^2) ∧
    Q.avg (selfCost Q h S) ≤ 4*tr (C₁*H^2) := by
  have g := (Pts).mono fun x => scatter_cap Q h (S.lines x) (S.P x) (k.rule x)
    (fun j l => k.pair x j x l)
  have f := (Pts).mono fun x => (gap_cap' Q h (S.lines x) (S.P x) (k.rule x)).trans
    (lost_cap h (S.lines x) (S.P x))
  rw [Draw.scale,delta_average h S] at g f
  unfold intra selfCost
  rw [Grid.draw,Grid.draw]
  constructor <;> linarith only [g,f]

/-- Combine the two costs while retaining the directional correction (eq:deduct). -/
theorem joint :
    Q.avg (intra Q h S) + Q.avg (selfCost Q h S) ≤
      2417/1000*(2*tr (C₁*H^2)) + (1/3)*(2*drift S H) := by
  have g := (Pts).mono fun x => local_joint Q h (S.lines x) (S.P x) (k.rule x)
    (fun j l => k.pair x j x l)
  simp only [Draw.add,Draw.scale,delta_average h S,relief_sum h S] at g
  unfold intra selfCost
  rwa [Grid.draw,Grid.draw]

#print axioms joint
#print axioms separate
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

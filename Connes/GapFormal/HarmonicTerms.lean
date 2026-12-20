import Connes.GapFormal.HarmonicYoung

/-! costweighted.tex eq:deduct. Retain either sign of the common correction. -/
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

variable (l : E*X = E*H*E) (m : X*E = E*H*E)
  (z : D*Y = D*H*D) (w : Y*D = D*H*D)


include h e d

/-- The spare mass is nonnegative (eq:deduct). -/
lemma spare_nn : 0 ≤ spare H E D := by
  unfold spare
  linarith only [match_total h e d]

include l m z w

/-- Bound the common inverse cost both with and without the signed correction (eq:deduct). -/
lemma alternatives {r : ℝ} (v : 0 ≤ r) :
    2*r*burden a b H E D ≤ r^2*ends H E D + spare H E D ∧
    2*r*burden a b H E D ≤ r^2*ends H E D + spare H E D + 2*interaction H E D := by
  have f := local_young a b h e d l m w r v
  have g := local_young b a h d e z w m r v
  have k := split_delta d e H
  rw [delta_sym H D] at k
  unfold burden spare ends
  constructor
  · linarith only [f,g,k,split_delta e d H,match_bound e d h.posSemidef.isHermitian.eq]
  · linarith only [f,g,k,split_delta e d H,both_cross h e d]

#print axioms alternatives
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice

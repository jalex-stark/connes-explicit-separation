import Connes.GapFormal.DecodeMargin

/-! costrank.tex, eq:rank. Algebra of the rank and moment estimates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable {b a c G d t w s l x y z e r u v : ℝ}


/-- Translate the moment and rank hypotheses into the scalar comparison (eq:rank). -/
lemma rank_main (hw : 1-x+gamma*(x-y) ≤ θ) (hy : y ≤ u+c)
    (hu : u ≤ z-b*(b-w)/2) (hz : 2*z ≤ 1+b^2-(1+b)*l)
    (hx : 2*x ≥ 2*z+(r-b^2)+(t-l^2)) :
    1-2*θ ≤ main b l w r t+2*gamma*c := by
  unfold main diff gamma
  unfold gamma at hw
  linarith only [hw,hy,hu,hz,hx]

/-- The strict rank and covariance margins contradict the assumed loss threshold (eq:rank). -/
lemma incompatible (p : 1-2*θ ≤ x+2*gamma*c) (q : 2*gamma*c ≤ 1003/100000)
    (k : x < 9/1000) : False := by
  unfold θ at p
  linarith only [p,q,k]

#print axioms rank_main
#print axioms incompatible
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice

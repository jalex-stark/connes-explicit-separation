import Connes.GapFormal.ScoreMoment

/-! costdirections.tex. Scalar variations of a density are paid by the directional
variance operator. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 660000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Score
open Fee Bill BridgeLift

open Flow
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)

include p g in
/-- Cauchy–Schwarz for the trace against a normalized positive matrix (sec:directions). -/
lemma density_cs {Y : Op ι} (s : Yᴴ = Y) : tr (Y*X)^2 ≤ tr (Y*X*Y) := by
  have r := HS.cs (Y*root p) (root p)
  rw [sqF,sqF,dot,dot,dot,conjTranspose_mul,s,root_star,root_sq,g,mul_one] at r
  rw [cycle,root_sq] at r
  rw [Matrix.mul_assoc (root p) Y,rotate (root p)] at r
  rw [rotate X Y] at r
  rw [cycle Y X Y]
  simpa only [Matrix.mul_assoc,root_sq] using r

/-- Sum of the scalar directional variances at the given density (sec:directions). -/
def spread (X : Op ι) := sumE S fun x l i =>
  (tr (letter S x l i*X) - tr ((S.M x).E i*X))^2

include p g in
/-- The primary variance operator covers the scalar directional spread (sec:directions). -/
theorem spread_le : spread S X ≤ tr (C₁*X) := by
  rw [← fluct_mass,fluct_pair,tr_agg]
  refine sum_mono S fun x l i => ?_
  have c := density_cs p g (fluct_star S x l i)
  simpa only [fluct,Matrix.sub_mul,tr_sub] using c

#print axioms spread_le
end Score
end Grove
end MIPStar.GapFormal.ScalePrice

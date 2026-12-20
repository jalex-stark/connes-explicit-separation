import Connes.GapFormal.DecodeShape

/-! costrank.tex. Both line estimates for w with the same s. -/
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

variable [Nontrivial B] (q : Draw ι) (φ : ι → B → A) (f : ι → A) (p : Draw B)


/-- Center agreement and add the mass outside the first two ranks (sec:directions). -/
def signedHit := 2*home q φ f p-1+rest (row q φ p)
/-- Centered agreement of the closest report (sec:directions). -/
def affinity := 2*best q φ f-1

omit [Nontrivial B] in
/-- The average rank vector is a decreasing probability vector (sec:directions). -/
lemma row_shape : Shape (row q φ p) :=
  shape_mean q (fun i => shape_left B (p.map (φ i)))

/-- Control the centered hit by best agreement and remaining mass (sec:directions). -/
lemma alt1 : signedHit q φ f p ≤ affinity q φ f + rest (row q φ p) := by
  unfold signedHit affinity
  linarith only [home_le q φ f p]

/-- Control the centered hit by the rank gap with a collision allowance (sec:directions). -/
theorem alt2 {d : ℝ} (hd : 0 ≤ d) (h : HS.Collision q φ d) :
    signedHit q φ f p ≤ spread (row q φ p)*affinity q φ f + (d+2*√(delta q φ p)) := by
  have a := best_pos q φ f
  have b := sub_nonneg.mpr (best_cap q φ f)
  have k := mul_le_mul_of_nonneg_right (leader q φ p) a
  have g := mul_le_mul_of_nonneg_right (deputy q φ p h) b
  have s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (show 0 ≤ second p from p.pos _) (sub_le_self 1 a)) hd
  unfold signedHit rest spread affinity
  linarith only [home_cost q φ f p,k,g,s,mul_le_mul_of_nonneg_left (second_cap p) hd]

#print axioms alt1
#print axioms alt2
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice

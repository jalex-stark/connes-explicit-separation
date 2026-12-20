import Connes.GapFormal.DecodeFlat

/-! costrank.tex, eq:rank. Rearrangement with the flattened reference vector. -/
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


variable (p : Draw B) (v : B → A → ℝ)

omit [Fintype B] in
/-- The scalar inner product is symmetric (eq:rank). -/
lemma inner_flip (f g : A → ℝ) : inner f g = inner g f := by simp only [inner,mul_comm]

/-- A decreasing vector pairs better with the mean of the sorted observations (eq:rank). -/
theorem major (z : Rank A → ℝ) (h : Antitone z) :
    inner (down (meanV p v)) z ≤ p.E fun i => inner (down (v i)) z := by
  have k := p.mono fun i => down_pair (v i) h (order (meanV p v))
  simp only [p.sum,p.scale] at k
  rw [inner_flip]
  simp only [fun i => inner_flip (down (v i)) z]
  exact k

variable [Nontrivial A] (u z : Rank A → ℝ)

/-- Retain the first-coordinate loss when testing a majorization inequality (eq:rank). -/
lemma flat_bound (k : inner u (flat z) ≤ inner z (flat z)) :
    inner u z ≤ mass z - spread z*(z (one A)-u (one A)) := by
  simp only [flat_inner,inner_self] at k
  linarith only [k]

#print axioms major
#print axioms flat_bound
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice

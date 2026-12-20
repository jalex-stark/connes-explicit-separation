import Connes.GapFormal.DecodeLeaders

/-! costrank.tex. Sorted distributions and first two coordinates. -/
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


/-- Normalized decreasing masses on a common alphabet (sec:directions). -/
structure Shape (v : Rank A → ℝ) : Prop where
  pos : ∀ i, 0 ≤ v i
  total : ∑ i, v i = 1
  anti : Antitone v

/-- Sorting a padded law gives a decreasing probability vector (sec:directions). -/
lemma shape_left (B : Type) [Fintype B] (p : Draw A) : Shape (down (left B p.w)) := by
  refine ⟨fun i => ?_,by rw [down_sum,left_sum,p.total],desc _⟩
  unfold down
  cases order (left B p.w) i with
  | inl x => exact p.pos x
  | inr _ => exact le_rfl

/-- A mean of decreasing probability vectors has the same properties (sec:directions). -/
lemma shape_mean (p : Draw B) {u : B → Rank A → ℝ} (h : ∀ i, Shape (u i)) :
    Shape (meanV p u) := by
  refine ⟨fun j => p.nn fun i => (h i).pos j,?_,fun i j k =>
    p.mono fun a => (h a).anti k⟩
  unfold meanV
  rw [← p.sum u]
  simp only [(h _).total,p.const]

variable [Nontrivial A] {z : Rank A → ℝ}

/-- Difference of the first two ranks (sec:directions). -/
def spread (z : Rank A → ℝ) := z (one A)-z (two A)
/-- Mass outside the first two ranks (sec:directions). -/
def rest (z : Rank A → ℝ) := 1-z (one A)-z (two A)

/-- The leading gap is nonnegative (sec:directions). -/
lemma Shape.bp (h : Shape z) : 0 ≤ spread z := sub_nonneg.mpr (h.anti (before A).le)

/-- The remaining mass is nonnegative (sec:directions). -/
lemma Shape.lp (h : Shape z) : 0 ≤ rest z := by
  have k := (pair_le z h.pos (before A).ne).trans h.total.le
  unfold rest
  linarith only [k]

/-- The gap and remaining mass sum to at most one (sec:directions). -/
lemma Shape.lu (h : Shape z) : rest z ≤ 1-spread z := by
  unfold rest spread
  linarith only [h.pos (two A)]

#print axioms shape_mean
#print axioms Shape.lp
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice

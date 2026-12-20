import Connes.GapFormal.PadSlots

/-! costfirst.tex. Scalar readout and exact labels for raw lines. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Wide
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))

namespace Chart
variable (c : Chart F E Z)
local notation "Domain" => ((V F × Z) × (V F × Z))
variable [DecidableEq E] (Q : Lines F → Projectors (Answer F) ι)
local notation "S₁" => (scan c.geometry (c.instruments Q))

/-- Verify the raw report and exact label properties of the padded measurements
(sec:intermediate). -/
def review (q : Fintype.card F = 2^18) :
    Review (c.slots q) (c.instruments Q) c.labels (Answer F) where
  Q w := Q (base w)
  read _ i a := c.send (readAt i a)
  observed w i := c.observed Q _ _ _
  collision _ := by
    intro a b h
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact small_collision q a b h
  exact_read a w := by
    refine ⟨answer a (base w),fun t => ?_⟩
    simp only [reads,labels,slots,proj,Equiv.apply_symm_apply]
    rfl

/-- Evaluate physical report projectors against a density to get a classical law
(sec:intermediate). -/
def measured {X : Op ι} (p : 0 ≤ X) (g : tr X = 1) (w : Lines F) :
    Draw (Answer F) where
  w i := tr ((Q w).E i*X)
  pos i := positive_pair ((Q w).pos i) p
  total := by rw [← tr_sum,← Matrix.sum_mul,(Q w).sum,Matrix.one_mul,g]

omit [Field F] [Field E] [Fintype Z] [AddCommGroup Z] [Module F Z] in
/-- Restrict a sum supported on the encoded letters to the raw alphabet (sec:intermediate). -/
theorem narrow (v : E → ℝ) (h : ∀ j, (∀ i, c.send i ≠ j) → v j = 0) :
    ∑ i : F, v (c.send i) = ∑ j, v j := by
  rw [← sum_image c.send.injective.injOn (f:=v)]
  refine sum_subset (subset_univ _) fun j _ k => h j fun i e => ?_
  exact k (mem_image.mpr ⟨i,mem_univ _,e⟩)

#print axioms review
#print axioms narrow
end Chart
end MIPStar.GapFormal.ScalePrice.Wide

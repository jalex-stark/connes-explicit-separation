import Connes.GapFormal.BatchNumerator
import Connes.GapFormal.MeanReadout

/-! Dinur/paper/costreuse.tex. Apply the fixed-report estimate to
a hidden slot followed by the appropriate private line sampler. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- Input to the one-sided estimates. On a joint system the scalar projectors act on one tensor
factor (sec:reuse). -/
structure Scan (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  lines : Point F → Draw (Line F)
  P : Point F → Line F → Projectors F ι

namespace Scan
variable [DecidableEq ι] (S : Scan F ι) (u : ι → ℂ)
  (f : Fin 12 → Point F) (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Point measurement with the private line averaged out (sec:reuse). -/
def M (z : Point F) := avg (S.lines z) (S.P z)

/-- Sample a uniform slot and then a line through its point (sec:reuse). -/
def hidden := (U₁₂).bind fun i => (S.lines (f i)).map (i,·)

/-- Hash the projective readout on the selected line (sec:reuse). -/
def firstP (x : Fin 12 × Line F) := HS.coarse (S.P (f x.1) x.2) (k x.1)

/-- Hash the averaged point measurement at the second slot (sec:reuse). -/
def secondM (i : Fin 12) := localPOVM (S.M (f i)) (k i)

/-- Failure effect of the report against the hidden slot (sec:reuse). -/
def loss := penalty (S.hidden f) (S.firstP f k) Prod.fst Q

/-- Require the report to commute with every scalar line measurement (sec:reuse). -/
def free := ∀ b z w c, Commute (Q.E b) ((S.P z w).E c)

/-- The second slot failure for a fixed report is its hidden line cost (sec:reuse). -/
lemma equal_wrong (b : Digest) (v : ι → ℂ) :
    (U₁₂).E (fun j => ip v (v-(S.secondM f k j).E (b j) *ᵥ v)) =
    paid (S.hidden f) (S.firstP f k) (b ∘ Prod.fst) v := by
  simp only [secondM,M,avg_wrong,paid,hidden,Draw.bind_E,Draw.map_E]
  rfl

/-- Expected bill for the given points and hash functions (sec:reuse). -/
def debt := bill (S.hidden f) (S.firstP f k) u (S.secondM f k) Prod.fst

/-- Bound the bill by the report loss with its quadratic correction (sec:reuse). -/
theorem debt_bound (h : S.free Q) :
    S.debt u f k ≤ numerator*ip u (S.loss f k Q *ᵥ u) - 4*N₂ (S.loss f k Q *ᵥ u) :=
  upper (S.hidden f) (S.firstP f k) u (S.secondM f k) _ Q
    (fun b x c => coarse_comm _ _ (h b (f x.1) x.2) c)
    (fun b j c => avg_comm _ _ _ (h b (f j)) c) (S.equal_wrong f k)

#print axioms equal_wrong
#print axioms debt_bound
end Scan
end Leakage
end MIPStar.GapFormal.ScalePrice

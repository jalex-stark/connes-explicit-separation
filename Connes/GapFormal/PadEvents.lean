import Connes.GapFormal.PadScore
import Connes.GapFormal.PredictionScore
import Connes.GapFormal.CompressedPair

/-! costfirst.tex. Strip the padding from the point consistency test. -/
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

open Decoder
variable (v : ι × κ → ℂ) (M : Lines F → Projectors (Answer F) ι)
  (N : Lines F → Projectors (Answer F) κ)

/-- Successful raw labels with a separate failure outcome (sec:intermediate). -/
abbrev Outcome (F : Type) [Field F] := Option (Label F)

/-- Probability of a mismatch between lines through the sampled point (sec:intermediate). -/
def clash :=
  (Pts).E fun x => (Dirs).E fun d => (Dirs).E fun e =>
    event v (M (through x d)) (N (through x e))
      (fun a b => decide (readAt d.2 a ≠ readAt e.2 b))

/-- Disagreement with the inferred label, with no charge on failed decoding (sec:intermediate). -/
def predict (m : POVM (Outcome F) ι) :=
  (Pts).E fun x => (Dirs).E fun d =>
    ∑ a : Label F, ∑ b : Answer F,
      if a.val x ≠ readAt d.2 b then
        BridgeJoin.pair v (m.E (some a)) ((N (through x d)).E b) else 0

/-- Average successful-label disagreement over the two player roles (sec:intermediate). -/
def active (m : POVM (Outcome F) ι) (n : POVM (Outcome F) κ) :=
  (predict v N m + predict (reverse v) M n)/2

namespace Chart
variable (c : Chart F E Z) [DecidableEq E]
omit [Module F Z] in
/-- The padded point comparison equals the physical raw disagreement (sec:intermediate). -/
lemma actual_P :
    c.geometry.rawP (c.instruments M) (c.instruments N) v = clash v M N := by
  rw [Geometry.rawP,clash,← c.proj_avg]
  refine (All).cong fun x => ?_
  simp only [geometry,Draw.map_E,prompt,c.asked,HS.coarse,event_group,coded]
  simp only [event,decide_eq_true_eq,ne_eq,c.send.injective.eq_iff]

#print axioms actual_P
end Chart
end MIPStar.GapFormal.ScalePrice.Wide

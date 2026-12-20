import Connes.GapFormal.ArcTests

/-! costfirst.tex. Old loss at one physical orientation of the two addresses. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Data" => (Draw.product (Pairs) (Wts))

/-- One orientation's price of the line, endpoint and opening comparisons (sec:intermediate). -/
def onSite (d : Bool) := ledger u (P d (key d p)) (M.line d (key d p))
  (N.line d (key d p)) (N.full d p w) (payload r e c d p w) (M.pref d p w) r.sym

/-- Charge the two-sided target disagreement to the two oriented prices and initial clash
(sec:intermediate). -/
lemma paid (q : Fintype.card F = 2^18) :
    err u (P false p.1) (Q true p.2) Option.isSome Option.isSome
      (target r e c p w false) (target r e c p w true) ≤
    99/100*(onSite u M N P r e c p w false+
      onSite (reverse u) N M Q r e c p w true+100*startCost u M N p w) := by
  refine (both u (P false p.1) (Q true p.2) (M.full true p w) (N.full false p w)
    _ _).trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add ?_ ?_) _)
    (by norm_num))
  · exact on_side u (P false p.1) (M.line false p.1) (N.line false p.1)
      (N.full false p w) (M.pref false p w) r e c p w q false
  · exact on_side (reverse u) (Q true p.2) (N.line true p.2) (M.line true p.2)
      (M.full true p w) (N.pref true p w) r e c p w q true

/-- Use the original game gap to bound the mean cost at one physical orientation
(sec:intermediate). -/
theorem orientation (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤
      (Data).E fun z => firstCharge u M N P Q r e c z.1 z.2 := by
  rw [Draw.product_E]
  refine (old_gap r e u (P false) (Q true) q).trans (Draw.mono _ fun x => ?_)
  have h := at_pair u (P false x.1) (Q true x.2) r e c x q
    _ (fun w => paid u M N P Q r e c x w q)
  refine h.trans_eq ?_
  change _ = (Wts).E fun w => firstCharge u M N P Q r e c x w
  have eq (w : First.Weight F) :
      firstCharge u M N P Q r e c x w =
        miss u (P false x.1)+miss (reverse u) (Q true x.2)+
        (onSite u M N P r e c x w false+
        onSite (reverse u) N M Q r e c x w true+100*startCost u M N x w) := by
    simp only [firstCharge,partialCost,onSite,ledger,failureCost,inferred,lines,
      anchor,prefixCost,key,ite_true,Bool.false_eq_true,ite_false]
    ring
  simp only [eq,Draw.add,Draw.const]

#print axioms orientation
end MIPStar.GapFormal.ScalePrice.First.Arc

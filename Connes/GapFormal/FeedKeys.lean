import Connes.GapFormal.FeedResult

/-! costcircuit.tex. Pilot and type aliases on actual field coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


/-- Binary vectors of specified length (sec:packing). -/
abbrev Bits (n : ℕ) := Fin n → Bit

/-- Partition the coordinate indices into two consecutive groups (sec:packing). -/
def partitionBits (m n : ℕ) (g : m+n = 18) : Fin m ⊕ Fin n ≃ Fin 18 :=
  finSumFinEquiv.trans (finCongr g)

variable {F : Type} [Field F] [Algebra (ZMod 2) F] (e : Frame F)

/-- Read a bit vector as the two groups of bits (sec:packing). -/
def parts (m n : ℕ) (g : m+n = 18) : F ≃ Bits m × Bits n :=
  (e.equivFun.toEquiv.trans (Equiv.arrowCongr (partitionBits m n g).symm (Equiv.refl _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Name every pilot code by an eleven-bit word (sec:packing). -/
def code11 : Bits 11 ≃ First.Slot.Codes :=
  Fintype.equivOfCardEq (by simp [Bits,Bit,ZMod.card])

/-- Identify a single binary digit with a Boolean flag (sec:packing). -/
def code1 : Bits 1 ≃ Bool := Fintype.equivOfCardEq (by simp [Bits,Bit,ZMod.card])

/-- Use the binary basis to split pilot and flag entries (sec:packing). -/
def switches : Control F where
  pilot := (parts e 11 7 rfl).trans (Equiv.prodCongr code11
    (Fintype.equivOfCardEq (by simp [Bits,Bit,Extra,ZMod.card])))
  flag := (parts e 1 17 rfl).trans (Equiv.prodCongr code1
    (Fintype.equivOfCardEq (by simp [Bits,Bit,High,ZMod.card])))

/-- Recover the selected mode using the first eleven bits (sec:packing). -/
lemma play_at (x : F) : play (switches e) x =
    kind (code11 (fun i => e.equivFun x (partitionBits 11 7 rfl (.inl i)))) := rfl

/-- Recover the selected flag from its one designated bit (sec:packing). -/
lemma bit_at (x : F) : bit (switches e) x =
    code1 (fun i => e.equivFun x (partitionBits 1 17 rfl (.inl i))) := rfl

#print axioms switches
#print axioms play_at
#print axioms bit_at
end MIPStar.GapFormal.ScalePrice.Feed

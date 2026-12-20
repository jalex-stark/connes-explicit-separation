import Connes.GapFormal.CircuitFull

/-! costcircuit.tex. Address storage with all 171 coefficients in binary. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [Algebra (ZMod 2) F] (e : Frame F)

/-- Count the seventeen position coordinates (sec:packing). -/
lemma axes : Fintype.card Axis = 17 := by rw [Fintype.card_option,Fintype.card_fin]

/-- Count the 153 unordered quadratic monomials including diagonal pairs (sec:packing). -/
lemma pairs : Fintype.card (Sym2 Axis) = 153 := by
  rw [Sym2.card,axes]
  decide

/-- Allocate binary coordinates for a family of field elements (sec:packing). -/
def group [Fintype I] {n : ℕ} (k : Fintype.card I = n) : Input F (I → F) (n*18) where
  bank := (Input.vec I (Input.bits e)).bank
  legal := (Input.vec I (Input.bits e)).legal
  count := (Input.vec I (Input.bits e)).count.trans_eq (by rw [k])

omit [Fintype F] in
/-- The grouped binary layout permits all linear observations (sec:packing). -/
lemma group_full [Fintype I] {n : ℕ} (k : Fintype.card I = n) : (group e k).Full :=
  (Input.full_bits e).vec (I:=I)

omit [Fintype F] in
/-- Access the bits of any entry of the grouped layout (sec:packing). -/
lemma group_at [Fintype I] {n : ℕ} {k : Fintype.card I = n} {y : X → I → F}
    (h : (group e k).Has a y) (i : I) : Unpacked e a (fun x => y x i) :=
  Input.unpacked (Input.vec_at (Input.bits e) h i)

/-- Store all 171 coefficients of a quadratic address by their bits (sec:packing). -/
def word : Input F (Addr F) (171*18) :=
  (Input.bits e).prod ((group e axes).prod (group e pairs))

omit [Fintype F] in
/-- The complete binary address layout supports every linear observation (sec:packing). -/
lemma word_full : (word e).Full :=
  (Input.full_bits e).prod ((group_full e axes).prod (group_full e pairs))

#print axioms word
#print axioms word_full
#print axioms group_at
end MIPStar.GapFormal.ScalePrice.Wiring

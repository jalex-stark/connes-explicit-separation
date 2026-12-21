import Connes.GapFormal.SecantWidths

/-! Dinur/paper/costpacked.tex, costreuse.tex and costscaleprice.tex.
Alphabets of a single trial. No role for the trial mixture, slot number
or unrevealed parameters is included in a prompt (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

section

/-- Index in the list of linear weights on the discrepancy array. -/
abbrev Weight := Fin (2^86)
/-- The full player sees one common list index for all 18 hashes. -/
abbrev Index := Fin (2^21)
/-- Alphabet of a nine-bit tag. -/
abbrev Nine := Fin 512
/-- Alphabet of a seven-bit digest entry. -/
abbrev Seven := Fin 128
/-- The 29-bit list index and the shared nine-bit key component. -/
abbrev BatchKey := Fin (2^29) × Nine

/-- Eighteen-dimensional point over the evaluation field. -/
abbrev Point (F : Type) := Fin 18 → F
/-- A direction coordinate and seventeen intercepts. -/
abbrev Line (F : Type) := Point F
/-- Two unrestricted point vectors together with a batch key. -/
abbrev Batch (F : Type) := Point F × Point F × BatchKey
/-- Full continuation point and common report hash index. -/
abbrev Packet (F : Type) := Point F × Index
/-- Disjoint union of the original address alphabets. -/
abbrev Site (X Y : Type) := X ⊕ Y
/-- Orientation, both addresses and the discrepancy weight index. -/
abbrev Pair (X Y : Type) := Bool × X × Y × Weight
/-- Coordinates of a continuation preceding the selected stage. -/
abbrev Past (F : Type) {m : ℕ} (j : Fin m) := Fin j.val → F
/-- A stage number and its dependent prefix. -/
abbrev Short (F : Type) := Σ j : Fin 18, Past F j

/-- Format-tagged disjoint union. The line contains a direction index and 17 intercepts. The
batch has two unrestricted vectors and a key. -/
abbrev Prompt (X Y F : Type) :=
  (Site X Y × Line F) ⊕ (Site X Y × Batch F) ⊕
  (Pair X Y × Packet F) ⊕ (Pair X Y × Short F)

/-- A single line addressed to the left player witnesses nonemptiness. -/
scoped instance {X Y F : Type} [Nonempty X] [Nonempty F] : Nonempty (Prompt X Y F) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u⟩ := ‹Nonempty F›
  exact ⟨.inl (.inl x, fun _ => u)⟩

/-- Fifteen coefficients of a degree-at-most-fourteen line answer. -/
abbrev Word (F : Type) := Fin 15 → F
/-- Twelve compressed entries of seven bits each. -/
abbrev Digest := Fin 12 → Seven
/-- Nineteen successive claims and eighteen nine-bit tags. -/
abbrev Chain (F : Type) := (Fin 19 → F) × (Fin 18 → Nine)
/-- Fifty-seven coefficients of a degree-at-most-fifty-six report. -/
abbrev Report (F : Type) := Fin 57 → F

/-- Only one component is read and encoded per prompt. -/
abbrev Reply (F : Type) := Word F × Digest × Chain F × Report F

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
/-- Form a line prompt at the stated address. -/
def line (i : Site X Y) (w : Line F) : Prompt X Y F := .inl (i,w)
/-- Form a keyed batch prompt at the stated address. -/
def batch (i : Site X Y) (b : Batch F) : Prompt X Y F := .inr (.inl (i,b))
/-- Send the full continuation at a chosen ordered pair. -/
def full (t : Pair X Y) (r : Packet F) : Prompt X Y F := .inr (.inr (.inl (t,r)))
/-- Send only the stage and past continuation at a chosen pair. -/
def short (t : Pair X Y) (j : Fin 18) (u : Past F j) : Prompt X Y F :=
  .inr (.inr (.inr (t,⟨j,u⟩)))

/-- Address selected by the orientation bit. -/
def front (t : Pair X Y) : Site X Y := if t.1 then .inr t.2.2.1 else .inl t.2.1
/-- Reverse the orientation without changing the addresses or weight. -/
def back (t : Pair X Y) : Pair X Y := (!t.1,t.2)

/-- Extract the local address at which a prompt is answered. -/
def site : Prompt X Y F → Site X Y
  | .inl z => z.1
  | .inr (.inl z) => z.1
  | .inr (.inr (.inl z)) => front z.1
  | .inr (.inr (.inr z)) => front z.1

/-- Assign the eighteen prefix stages consecutive format indices. -/
def stage (j : Fin 18) : Format := ⟨j.val+3,by omega⟩

/-- Classify a visible prompt into its physical encoding format. -/
def kind : Prompt X Y F → Format
  | .inl z => z.1.elim (fun _ => 0) (fun _ => 21)
  | .inr (.inl z) => z.1.elim (fun _ => 1) (fun _ => 22)
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr z)) => stage z.2.1

/-- Restrict a continuation point to the coordinates preceding a stage. -/
def past {m : ℕ} (j : Fin m) (u : Fin m → F) : Past F j := fun i => u ⟨i.val,lt_trans i.isLt j.isLt⟩

/-- Splice a fixed past with a fresh challenge suffix and hash index. -/
def join (j : Fin 18) (u : Point F) (z : Packet F) : Packet F :=
  (fun i => if i < j then u i else z.1 i,z.2)

omit [Fintype F] in
/-- Splicing leaves the visible past unchanged. -/
theorem past_join (j : Fin 18) (u : Point F) (z : Packet F) :
    past j (join j u z).1 = past j u := by
  funext i
  exact if_pos i.isLt

omit [Fintype F] in
/-- Splicing takes the current challenge from the fresh suffix. -/
lemma now (j : Fin 18) (u : Point F) (z : Packet F) : (join j u z).1 j = z.1 j :=
  if_neg (lt_irrefl _)

end

/-! Dinur/paper/costdirect.tex and costreuse.tex with the widths used
in costscaleprice.tex. Kraft count for the actual tagged union (sec:direct). -/
variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]

section

/-- Only the two address caps and field size enter the packet count. -/
structure Sizes (X Y F : Type) [Fintype X] [Fintype Y] [Fintype F] : Prop where
  x : Fintype.card X ≤ 2^100
  y : Fintype.card Y ≤ 2^98
  field : Fintype.card F = 2^18

namespace Sizes
set_option exponentiation.threshold 2048
variable (h : Sizes X Y F)

/-- Each prefix adds eighteen question bits and keeps a 1,026-bit reply. -/
lemma short_bits (j) : widths.ask (stage j) = 293+18*j.val ∧ widths.reply (stage j) = 1026 := by
  fin_cases j <;> decide

include h
/-- Both addresses, orientation and weight fit into 285 bits. -/
lemma names : Fintype.card (Pair X Y) ≤ 2^285 := by
  simp only [Pair,Weight,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.x
    (Nat.mul_le_mul_right _ h.y))).trans (by decide)

/-- A line description without its address uses 324 bits. -/
lemma line_sz : Fintype.card (Line F) = 2^324 := by
  simp only [Line,Point,Fintype.card_fun,Fintype.card_fin,h.field]
  decide

/-- A batch description without its address uses 686 bits. -/
lemma batch_sz : Fintype.card (Batch F) = 2^686 := by
  simp only [Batch,Point,BatchKey,Nine,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,h.field]
  decide

/-- A full prompt has at most 2^630 possibilities. -/
lemma full_sz : Fintype.card (Pair X Y × Packet F) ≤ 2^630 := by
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ h.names).trans ?_
  simp only [Packet,Point,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,h.field]
  decide

/-- Count the ordered pair and its visible prefix using eighteen bits per past coordinate. -/
lemma prefix_sz (j : Fin 18) :
    Fintype.card (Pair X Y)*Fintype.card (Past F j) ≤ 2^(285+18*j.val) := by
  simp only [Past,Fintype.card_fun,Fintype.card_fin,h.field,← pow_mul,pow_add]
  exact Nat.mul_le_mul_right _ h.names

omit h in
/-- Bound the Kraft sum for one block of equally long words. -/
lemma volume {n b a : ℕ} (h : n ≤ 2^b) :
    (n:ℝ)*((2:ℝ)⁻¹)^(b+a) ≤ ((2:ℝ)⁻¹)^a := by
  have e : (n:ℝ) ≤ 2^b := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [pow_add,← mul_assoc,inv_pow,mul_inv_cancel₀ (by positivity),one_mul]

/-- Kraft weight of one actual physical prompt. -/
def size (x : Prompt X Y F) := ((2:ℝ)⁻¹)^widths.ask (kind x)

/-- All eighteen short formats together use at most 18/256 of the Kraft sum. -/
lemma kraft_short :
    (∑ x : Pair X Y × Short F, size (.inr (.inr (.inr x)))) ≤ 18/256 := by
  rw [Fintype.sum_prod_type]
  change (∑ _ : Pair X Y, ∑ s : Short F, ((2:ℝ)⁻¹)^widths.ask (stage s.1)) ≤ _
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.sum_sigma,Finset.mul_sum]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)/256) ?_) (by norm_num)
  intro j _
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,(short_bits j).1,
    show 293+18*j.val = 285+18*j.val+8 by omega]
  exact (volume (a:=8) (h.prefix_sz j)).trans (by norm_num)

end Sizes

end

/-! Dinur/paper/costscaleprice.tex. Check both line and batch
lengths, plus both common-address formats, on the prompt union (sec:scaleprice). -/
namespace Sizes

set_option exponentiation.threshold 2048
variable (h : Sizes X Y F)
include h

/-- Sum the equal Kraft allowances for the two address types. -/
lemma split_cost {Z : Type} [Fintype Z] (n a : ℕ) (hz : Fintype.card Z = 2^n)
    (f : (X ⊕ Y) × Z → ℝ)
    (hx : ∀ x y, f (.inl x,y) = ((2:ℝ)⁻¹)^((100+n)+a))
    (hy : ∀ x y, f (.inr x,y) = ((2:ℝ)⁻¹)^((98+n)+a)) :
    ∑ z, f z ≤ ((2:ℝ)⁻¹)^a+((2:ℝ)⁻¹)^a := by
  have h₁ : Fintype.card X * Fintype.card Z ≤ 2^(100+n) := by
    rw [hz,pow_add]
    exact Nat.mul_le_mul_right _ h.x
  have h₂ : Fintype.card Y * Fintype.card Z ≤ 2^(98+n) := by
    rw [hz,pow_add]
    exact Nat.mul_le_mul_right _ h.y
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp only [hx,hy,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul]
  exact add_le_add (volume h₁) (volume h₂)

/-- The two line formats use at most half the Kraft capacity. -/
lemma kraft_line :
    (∑ x : Site X Y × Line F, size (.inl x)) ≤ 1/2 := by
  exact (h.split_cost 324 2 h.line_sz (fun x => size (.inl x))
    (fun _ _ => rfl) (fun _ _ => rfl)).trans (by norm_num)

/-- The two batch formats use at most a quarter of the Kraft capacity. -/
lemma kraft_batch :
    (∑ x : Site X Y × Batch F, size (.inr (.inl x))) ≤ 1/4 := by
  exact (h.split_cost 686 3 h.batch_sz (fun x => size (.inr (.inl x)))
    (fun _ _ => rfl) (fun _ _ => rfl)).trans (by norm_num)

/-- The full format uses at most an eighth of the Kraft capacity. -/
lemma kraft_full :
    (∑ x : Pair X Y × Packet F, size (.inr (.inr (.inl x)))) ≤ 1/8 := by
  change (∑ _ : Pair X Y × Packet F, ((2:ℝ)⁻¹)^(630+3)) ≤ _
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (volume (a:=3) h.full_sz).trans (by norm_num)

/-- The entire physical question alphabet satisfies the specified Kraft inequality. -/
theorem kraft : (∑ x : Prompt X Y F, ((2:ℝ)⁻¹)^widths.ask (kind x)) ≤ 1 := by
  change (∑ x : Prompt X Y F, size x) ≤ 1
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact (add_le_add h.kraft_line (add_le_add h.kraft_batch
    (add_le_add h.kraft_full h.kraft_short))).trans (by norm_num)

end Sizes

/-! Dinur/paper/costscaleprice.tex, costdirect.tex. Reply fields
selected by the prompt. Values of untransmitted fields are irrelevant (sec:scaleprice). -/

/-- Equality on the one answer field read by this prompt. -/
def Same : Prompt X Y F → Reply F → Reply F → Prop
  | .inl _, b, e => b.1 = e.1
  | .inr (.inl _), b, e => b.2.1 = e.2.1
  | .inr (.inr (.inl _)), b, e => b.2.2.1 = e.2.2.1
  | .inr (.inr (.inr _)), b, e => b.2.2.2 = e.2.2.2

/-- A packet can be completed with any other fields after decoding. -/
lemma store {D U : Type} [Nonempty D] [Fintype U] {n : ℕ} (v : D → U)
    (h : Fintype.card U ≤ 2^n) :
    ∃ (put : D → Fin (2^n)) (get : Fin (2^n) → D), ∀ x, v (get (put x)) = v x := by
  let j : U ↪ Fin (2^n) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin]))
  let p := fun x => j (v x)
  exact ⟨p,Function.invFun p,fun x => j.injective
    (show p (Function.invFun p (p x)) = p x from Function.invFun_eq ⟨x,rfl⟩)⟩

namespace Sizes
set_option exponentiation.threshold 2048
variable (h : Sizes X Y F) [Nonempty F]
include h

omit [Nonempty F] in
/-- Each of the four reply components fits its prescribed bit width. -/
lemma answer_sizes :
    Fintype.card (Word F) ≤ 2^270 ∧ Fintype.card Digest ≤ 2^84 ∧
    Fintype.card (Chain F) ≤ 2^504 ∧ Fintype.card (Report F) ≤ 2^1026 := by
  simp only [Word,Digest,Chain,Report,Seven,Nine,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,h.field]
  decide

/-- Encode the relevant field and recover it exactly on decoding. -/
lemma answer (x : Prompt X Y F) :
    ∃ (put : Reply F → Fin (2^widths.reply (kind x)))
      (get : Fin (2^widths.reply (kind x)) → Reply F), ∀ b, Same x (get (put b)) b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.answer_sizes
  rcases x with (⟨x|y,w⟩|⟨x|y,w⟩|⟨t,r⟩|⟨t,j,u⟩)
  · exact store (fun b : Reply F => b.1) h₁
  · exact store (fun b : Reply F => b.1) h₁
  · exact store (fun b : Reply F => b.2.1) h₂
  · exact store (fun b : Reply F => b.2.1) h₂
  · exact store (fun b : Reply F => b.2.2.1) h₃
  · exact store (n:=widths.reply (stage j)) (fun b : Reply F => b.2.2.2)
      (by rwa [(short_bits j).2])

/-- Construct a codec with the physical formats and the required answer round trip. -/
theorem codec :
    ∃ c : Codec widths (Prompt X Y F) (Reply F), c.kind = kind ∧
      ∀ x b, Same x (c.get x (c.put x b)) b := by
  choose put get hsame using h.answer
  exact ⟨⟨kind,h.kraft,put,get⟩,rfl,hsame⟩

end Sizes

end MIPStar.GapFormal.ScalePrice.Wire

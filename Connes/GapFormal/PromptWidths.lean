import Connes.GapFormal.PromptSpace

/-! Dinur/paper/costdirect.tex and costreuse.tex with the widths used
in costscaleprice.tex. Kraft count for the actual tagged union. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]

/-- Only the two address caps and field size enter the packet count (sec:direct). -/
structure Sizes (X Y F : Type) [Fintype X] [Fintype Y] [Fintype F] : Prop where
  x : Fintype.card X ≤ 2^100
  y : Fintype.card Y ≤ 2^98
  field : Fintype.card F = 2^18

namespace Sizes
set_option exponentiation.threshold 2048
variable (h : Sizes X Y F)

/-- Each prefix adds eighteen question bits and keeps a 1,026-bit reply (sec:direct). -/
lemma short_bits (j) : widths.ask (stage j) = 293+18*j.val ∧ widths.reply (stage j) = 1026 := by
  fin_cases j <;> decide

include h
/-- Both addresses, orientation and weight fit into 285 bits (sec:direct). -/
lemma names : Fintype.card (Pair X Y) ≤ 2^285 := by
  simp only [Pair,Weight,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.x
    (Nat.mul_le_mul_right _ h.y))).trans (by decide)

/-- A line description without its address uses 324 bits (sec:direct). -/
lemma line_sz : Fintype.card (Line F) = 2^324 := by
  simp only [Line,Point,Fintype.card_fun,Fintype.card_fin,h.field]
  decide

/-- A batch description without its address uses 686 bits (sec:direct). -/
lemma batch_sz : Fintype.card (Batch F) = 2^686 := by
  simp only [Batch,Point,BatchKey,Nine,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,h.field]
  decide

/-- A full prompt has at most 2^630 possibilities (sec:direct). -/
lemma full_sz : Fintype.card (Pair X Y × Packet F) ≤ 2^630 := by
  rw [Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ h.names).trans ?_
  simp only [Packet,Point,Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,h.field]
  decide

/-- Count the ordered pair and its visible prefix using eighteen bits per past coordinate
(sec:direct). -/
lemma prefix_sz (j : Fin 18) :
    Fintype.card (Pair X Y)*Fintype.card (Past F j) ≤ 2^(285+18*j.val) := by
  simp only [Past,Fintype.card_fun,Fintype.card_fin,h.field,← pow_mul,pow_add]
  exact Nat.mul_le_mul_right _ h.names

omit h in
/-- Bound the Kraft sum for one block of equally long words (sec:direct). -/
lemma volume {n b a : ℕ} (h : n ≤ 2^b) :
    (n:ℝ)*((2:ℝ)⁻¹)^(b+a) ≤ ((2:ℝ)⁻¹)^a := by
  have e : (n:ℝ) ≤ 2^b := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [pow_add,← mul_assoc,inv_pow,mul_inv_cancel₀ (by positivity),one_mul]

/-- Kraft weight of one actual physical prompt (sec:direct). -/
def size (x : Prompt X Y F) := ((2:ℝ)⁻¹)^widths.ask (kind x)

/-- All eighteen short formats together use at most 18/256 of the Kraft sum (sec:direct). -/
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
#print axioms Sizes.prefix_sz
#print axioms Sizes.kraft_short
end MIPStar.GapFormal.ScalePrice.Wire

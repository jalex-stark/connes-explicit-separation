import Connes.GapFormal.PromptWidths

/-! Dinur/paper/costscaleprice.tex. Check both line and batch
lengths, plus both common-address formats, on the prompt union. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
namespace Sizes
set_option exponentiation.threshold 2048
variable (h : Sizes X Y F)
include h

/-- Sum the equal Kraft allowances for the two address types (sec:scaleprice). -/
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

/-- The two line formats use at most half the Kraft capacity (sec:scaleprice). -/
lemma kraft_line :
    (∑ x : Site X Y × Line F, size (.inl x)) ≤ 1/2 := by
  exact (h.split_cost 324 2 h.line_sz (fun x => size (.inl x))
    (fun _ _ => rfl) (fun _ _ => rfl)).trans (by norm_num)

/-- The two batch formats use at most a quarter of the Kraft capacity (sec:scaleprice). -/
lemma kraft_batch :
    (∑ x : Site X Y × Batch F, size (.inr (.inl x))) ≤ 1/4 := by
  exact (h.split_cost 686 3 h.batch_sz (fun x => size (.inr (.inl x)))
    (fun _ _ => rfl) (fun _ _ => rfl)).trans (by norm_num)

/-- The full format uses at most an eighth of the Kraft capacity (sec:scaleprice). -/
lemma kraft_full :
    (∑ x : Pair X Y × Packet F, size (.inr (.inr (.inl x)))) ≤ 1/8 := by
  change (∑ _ : Pair X Y × Packet F, ((2:ℝ)⁻¹)^(630+3)) ≤ _
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (volume (a:=3) h.full_sz).trans (by norm_num)

/-- The entire physical question alphabet satisfies the specified Kraft inequality
(sec:scaleprice). -/
theorem kraft : (∑ x : Prompt X Y F, ((2:ℝ)⁻¹)^widths.ask (kind x)) ≤ 1 := by
  change (∑ x : Prompt X Y F, size x) ≤ 1
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  exact (add_le_add h.kraft_line (add_le_add h.kraft_batch
    (add_le_add h.kraft_full h.kraft_short))).trans (by norm_num)

end Sizes
#print axioms Sizes.kraft_line
#print axioms Sizes.kraft_batch
#print axioms Sizes.kraft
end MIPStar.GapFormal.ScalePrice.Wire

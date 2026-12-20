import Connes.GapFormal.PromptKraft

/-! Dinur/paper/costscaleprice.tex, costdirect.tex. Reply fields
selected by the prompt. Values of untransmitted fields are irrelevant. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
/-- Equality on the one answer field read by this prompt (sec:scaleprice). -/
def Same : Prompt X Y F → Reply F → Reply F → Prop
  | .inl _, b, e => b.1 = e.1
  | .inr (.inl _), b, e => b.2.1 = e.2.1
  | .inr (.inr (.inl _)), b, e => b.2.2.1 = e.2.2.1
  | .inr (.inr (.inr _)), b, e => b.2.2.2 = e.2.2.2

/-- A packet can be completed with any other fields after decoding (sec:scaleprice). -/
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
/-- Each of the four reply components fits its prescribed bit width (sec:scaleprice). -/
lemma answer_sizes :
    Fintype.card (Word F) ≤ 2^270 ∧ Fintype.card Digest ≤ 2^84 ∧
    Fintype.card (Chain F) ≤ 2^504 ∧ Fintype.card (Report F) ≤ 2^1026 := by
  simp only [Word,Digest,Chain,Report,Seven,Nine,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,h.field]
  decide

/-- Encode the relevant field and recover it exactly on decoding (sec:scaleprice). -/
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

/-- Construct a codec with the physical formats and the required answer round trip
(sec:scaleprice). -/
theorem codec :
    ∃ c : Codec widths (Prompt X Y F) (Reply F), c.kind = kind ∧
      ∀ x b, Same x (c.get x (c.put x b)) b := by
  choose put get hsame using h.answer
  exact ⟨⟨kind,h.kraft,put,get⟩,rfl,hsame⟩

end Sizes
#print axioms Sizes.answer_sizes
#print axioms Sizes.codec
end MIPStar.GapFormal.ScalePrice.Wire

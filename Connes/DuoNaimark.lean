module

public import Connes.MuxMain

@[expose] public section
/-! DUO §5. Rectangular models with unequal answer alphabets. -/
namespace MIPStar.Connes.Mux

open Matrix ThomGame.Analysis
open Dilate (rect rect_normalized rect_probability)
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
variable {A B ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {β : Type} [Fintype β] [DecidableEq β] [Inhabited β]

/-- Matrix coefficient of the jointly dilated state in one pair of outcomes. -/
theorem asymmetric_corr (S : QStrategy A B α β ι κ) (x : A) (y : B) (a : α) (b : β)
    {P : α → Matrix (Amp α ι) (Amp α ι) ℂ} {Q : β → Matrix (Amp β κ) (Amp β κ) ℂ}
    (hp : Family P) (hq : Family Q) (he : (J α ι)ᴴ * P a * J α ι = (S.alice x).E a)
    (hf : (J β κ)ᴴ * Q b * J β κ = (S.bob y).E b) :
    rectHSNorm 1 (P a * (J α ι * rect S.ψ * (J β κ)ᵀ) * (Q b)ᵀ)^2 = S.corr x y a b := by
  have eq : P a * (J α ι * rect S.ψ * (J β κ)ᵀ) * (Q b)ᵀ =
      (P a * J α ι) * rect S.ψ * (Q b * J β κ)ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [eq,rect_probability,gram hp,gram hq,he,hf]
  rfl

/-- The exact rectangular representation, with dimensions amplifying the
individual local dimensions. Includes the case of empty question types. -/
theorem asymmetric (S : QStrategy A B α β ι κ) :
    ∃ (d k : ℕ) (_ : NeZero d) (_ : NeZero k)
      (T : Matrix (Fin d) (Fin k) ℂ) (P : A → α → CMatrix d) (Q : B → β → CMatrix k),
      rectHSNorm 1 T = 1 ∧ (∀ x, Family (P x)) ∧ (∀ y, Family (Q y)) ∧
      ∀ x y a b, rectHSNorm 1 (P x a * T * Q y b)^2 = S.corr x y a b := by
  classical
  have hne : Nonempty (ι × κ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hh := S.norm_ψ
    simp [dotProduct] at hh
  haveI : Nonempty ι := ⟨hne.some.1⟩
  haveI : Nonempty κ := ⟨hne.some.2⟩
  choose P hp he using fun x => dilate (S.alice x)
  choose Q hq hf using fun y => dilate (S.bob y)
  let T := J α ι * rect S.ψ * (J β κ)ᵀ
  refine ⟨Fintype.card (Amp α ι), Fintype.card (Amp β κ), ⟨Fintype.card_pos.ne'⟩,
    ⟨Fintype.card_pos.ne'⟩, asFin T, fun x a => asFin (P x a), fun y b => asFin (Q y b)ᵀ,
    ?_, fun x => (hp x).toFin, fun y => (hq y).flip.toFin, ?_⟩
  · rw [asFin_norm]
    exact rect_normalized _ _ _ J_iso J_iso S.norm_ψ
  · intro x y a b
    rw [asFin_mul,asFin_mul,asFin_norm]
    exact asymmetric_corr S x y a b (hp x) (hq y) (he x a) (hf y b)

#print axioms asymmetric

end
end MIPStar.Connes.Mux

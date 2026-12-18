module

public import Connes.MuxNaimark
public import Connes.Dilate.Rect
public import Connes.MuxReindex

@[expose] public section
/-! MUX §1, generalized from Dilate, from arbitrary trusted quantum strategies to exact
rectangular models. Every correlation entry, including zero entries, is preserved.
Neither the strategy nor the state is required to be synchronous or tracial. -/
namespace MIPStar.Connes.Mux

open Matrix ThomGame.Analysis
open Dilate (rect rect_normalized rect_probability)
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] [Inhabited α]
variable {A B ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Squaring a single projected inclusion gives the original effect. -/
theorem gram {P : α → Matrix (Amp α ι) (Amp α ι) ℂ} (hP : Family P) (a : α) :
    (P a * J α ι)ᴴ * (P a * J α ι) = (J α ι)ᴴ * P a * J α ι := by
  rw [conjTranspose_mul,hP.adj,Matrix.mul_assoc,← Matrix.mul_assoc (P a),hP.idem,
    Matrix.mul_assoc]

/-- Matrix coefficient of the jointly dilated state in one pair of outcomes. -/
theorem corr (S : QStrategy A B α α ι κ) (x : A) (y : B) (a b : α)
    {P : α → Matrix (Amp α ι) (Amp α ι) ℂ} {Q : α → Matrix (Amp α κ) (Amp α κ) ℂ}
    (hp : Family P) (hq : Family Q) (he : (J α ι)ᴴ * P a * J α ι = (S.alice x).E a)
    (hf : (J α κ)ᴴ * Q b * J α κ = (S.bob y).E b) :
    rectHSNorm 1 (P a * (J α ι * rect S.ψ * (J α κ)ᵀ) * (Q b)ᵀ)^2 = S.corr x y a b := by
  have eq : P a * (J α ι * rect S.ψ * (J α κ)ᵀ) * (Q b)ᵀ =
      (P a * J α ι) * rect S.ψ * (Q b * J α κ)ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [eq,rect_probability,gram hp,gram hq,he,hf]
  rfl

/-- The exact rectangular representation, with dimensions amplifying the
individual local dimensions. Includes the case of empty question types. -/
theorem «convert» (S : QStrategy A B α α ι κ) :
    ∃ (d k : ℕ) (_ : NeZero d) (_ : NeZero k)
      (T : Matrix (Fin d) (Fin k) ℂ) (P : A → α → CMatrix d) (Q : B → α → CMatrix k),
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
  let T := J α ι * rect S.ψ * (J α κ)ᵀ
  refine ⟨Fintype.card (Amp α ι), Fintype.card (Amp α κ), ⟨Fintype.card_pos.ne'⟩,
    ⟨Fintype.card_pos.ne'⟩, asFin T, fun x a => asFin (P x a), fun y b => asFin (Q y b)ᵀ,
    ?_, fun x => (hp x).toFin, fun y => (hq y).flip.toFin, ?_⟩
  · rw [asFin_norm]
    exact rect_normalized _ _ _ J_iso J_iso S.norm_ψ
  · intro x y a b
    rw [asFin_mul,asFin_mul,asFin_norm]
    exact corr S x y a b (hp x) (hq y) (he x a) (hf y b)

#print axioms «convert»

end
end MIPStar.Connes.Mux

module

public import Connes.Dilate.Naimark
public import Connes.Dilate.Rect
public import Connes.Dilate.Reindex

@[expose] public section
/-! SQUARES.md §3, from arbitrary trusted quantum strategies to exact
rectangular models. Every correlation entry, including zero entries, is preserved.
Neither the strategy nor the state is required to be synchronous or tracial. -/
namespace MIPStar.Connes.Dilate

open Matrix ThomGame.Analysis
noncomputable section

variable {A B ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Squaring a single projected inclusion gives the original effect. -/
theorem gram {P : Fin 4 → Matrix (Amp ι) (Amp ι) ℂ} (hP : Family P) (a : Fin 4) :
    (P a * J ι)ᴴ * (P a * J ι) = (J ι)ᴴ * P a * J ι := by
  rw [conjTranspose_mul,hP.adj,Matrix.mul_assoc,← Matrix.mul_assoc (P a),hP.idem,
    Matrix.mul_assoc]

/-- Matrix coefficient of the jointly dilated state in one pair of outcomes. -/
theorem corr (S : QStrategy A B (Fin 4) (Fin 4) ι κ) (x : A) (y : B) (a b : Fin 4)
    {P : Fin 4 → Matrix (Amp ι) (Amp ι) ℂ} {Q : Fin 4 → Matrix (Amp κ) (Amp κ) ℂ}
    (hp : Family P) (hq : Family Q) (he : (J ι)ᴴ * P a * J ι = (S.alice x).E a)
    (hf : (J κ)ᴴ * Q b * J κ = (S.bob y).E b) :
    rectHSNorm 1 (P a * (J ι * rect S.ψ * (J κ)ᵀ) * (Q b)ᵀ)^2 = S.corr x y a b := by
  have eq : P a * (J ι * rect S.ψ * (J κ)ᵀ) * (Q b)ᵀ =
      (P a * J ι) * rect S.ψ * (Q b * J κ)ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [eq,rect_probability,gram hp,gram hq,he,hf]
  rfl

/-- The exact rectangular representation, with dimensions five times the
individual local dimensions. Includes the case of empty question types. -/
theorem «convert» (S : QStrategy A B (Fin 4) (Fin 4) ι κ) :
    ∃ (d k : ℕ) (_ : NeZero d) (_ : NeZero k)
      (T : Matrix (Fin d) (Fin k) ℂ) (P : A → Fin 4 → CMatrix d) (Q : B → Fin 4 → CMatrix k),
      rectHSNorm 1 T = 1 ∧ (∀ x, PVM (P x)) ∧ (∀ y, PVM (Q y)) ∧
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
  let T := J ι * rect S.ψ * (J κ)ᵀ
  refine ⟨Fintype.card (Amp ι), Fintype.card (Amp κ), ⟨Fintype.card_pos.ne'⟩,
    ⟨Fintype.card_pos.ne'⟩, asFin T, fun x a => asFin (P x a), fun y b => asFin (Q y b)ᵀ,
    ?_, fun x => (hp x).toFin, fun y => (hq y).flip.toFin, ?_⟩
  · rw [asFin_norm]
    exact rect_normalized _ _ _ J_iso J_iso S.norm_ψ
  · intro x y a b
    rw [asFin_mul,asFin_mul,asFin_norm]
    exact corr S x y a b (hp x) (hq y) (he x a) (hf y b)

/-- The interface in Statement.lean. -/
theorem rectangular : Statement := @«convert»

#print axioms «convert»
#print axioms rectangular

end
end MIPStar.Connes.Dilate

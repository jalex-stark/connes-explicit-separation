module

public import LeanMipstar.Game.Defs
public import Connes.GyzInterface

@[expose] public section
/-! Rectangular formulation of a finite quantum strategy, SQUARES.md §3. -/
namespace MIPStar.Connes.Dilate

open Matrix ThomGame.Analysis

/-- Four projection-valued outcomes. All orthogonality conditions are explicit. -/
structure PVM {d : ℕ} (P : Fin 4 → CMatrix d) : Prop where
  adj : ∀ a, (P a)ᴴ = P a
  idem : ∀ a, P a * P a = P a
  orth : ∀ a b, a ≠ b → P a * P b = 0
  total : ∑ a, P a = 1

/-- Arbitrary finite tensor-product strategies have exact rectangular models.
The right operator is already transposed. Normalization by 1 is the ordinary
Frobenius norm and agrees with the norm of the original bipartite state. -/
def Statement : Prop :=
  ∀ {A B ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : QStrategy A B (Fin 4) (Fin 4) ιA ιB),
    ∃ (d k : ℕ) (_ : NeZero d) (_ : NeZero k)
      (T : Matrix (Fin d) (Fin k) ℂ) (P : A → Fin 4 → CMatrix d) (Q : B → Fin 4 → CMatrix k),
      rectHSNorm 1 T = 1 ∧ (∀ x, PVM (P x)) ∧ (∀ y, PVM (Q y)) ∧
      ∀ x y a b, rectHSNorm 1 (P x a * T * Q y b)^2 = S.corr x y a b

end MIPStar.Connes.Dilate

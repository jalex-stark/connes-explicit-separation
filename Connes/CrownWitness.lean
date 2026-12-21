import Connes.CrownFinish
import Connes.Cut.Round

/-! SQUARES `4–5. Exclude rectangular realizations on arbitrary nonzero
state matrices. No estimate on the smallest Schmidt coefficient is used. -/
namespace MIPStar.Connes.Crown

open AltPort Matrix
noncomputable section
variable {d k : ℕ} {θ δ : ℝ}

/-- The output needed from the game. T has ordinary Frobenius norm one
and the mirror action is on the right, with Bob already transposed. -/
def Witness (θ : ℝ) : Prop :=
  ∃ (d k : ℕ) (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k),
    rectHSNorm 1 T = 1 ∧
    (∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ) ∧
    ∀ i : Fin 41, rectHSNorm 1 (((read u (words i)).val -
      (target (-1 : UnitaryMatrix d) i).val) * T) ≤ θ

theorem tiny_one (m : ℕ) : tiny m ≤ 1 := (tiny_anti (Nat.zero_le m)).trans (by simp [tiny])

end
end MIPStar.Connes.Crown

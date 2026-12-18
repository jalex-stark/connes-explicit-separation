module

public import Connes.CrownFinish
public import Connes.Cut.Program

@[expose] public section
/-! SQUARES `4–5. Exclude rectangular realizations on arbitrary nonzero
state matrices. No estimate on the smallest Schmidt coefficient is used. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis Matrix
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

/-- The improved rounding constant 24 and the 48 substitution constant. -/
theorem no_witness (g : Rigidity δ) (s : δ ≤ 1) (hθ : 0 ≤ θ)
    (w : 1152 * Real.sqrt θ ≤ δ) : ¬ Witness θ := by
  rintro ⟨d,k,T,u,v,hT,f,m⟩
  obtain ⟨n,hn,U,hU⟩ := Cut.common_corner_nonneg T u v hθ hT f m
  exact no_program g (by linarith only [w]) (by linarith only [w,s]) hU

theorem tiny_one (m : ℕ) : tiny m ≤ 1 := (tiny_anti (Nat.zero_le m)).trans (by simp [tiny])

/-- A power-of-two budget at all rigidity scales, with 11 bits of slack. -/
theorem no_witness_dyadic {m : ℕ} (g : Rigidity (tiny m)) :
    ¬ Witness (tiny ((m+11)*2)) := by
  apply no_witness g (tiny_one m) (tiny_pos _).le
  rw [← tiny_pow,Real.sqrt_sq (tiny_pos _).le]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (1152:ℝ) ≤ 2^11)
    (tiny_pos _).le).trans (tiny_mul le_rfl)

#print axioms no_witness
#print axioms no_witness_dyadic

end
end MIPStar.Connes.Crown

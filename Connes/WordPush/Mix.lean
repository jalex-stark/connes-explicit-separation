module

public import Connes.CrownTuned
public import Connes.WordPush.Blend

@[expose] public section
/-!
# An averaging lemma preserving midpoint-closed tests

Only an upper bound for the initial squared norm is needed, so a
single orbit length works for every test on the operator unit ball.
-/
namespace MIPStar.Connes.WordPush

open Crown ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

theorem mix_aux [NeZero h] (U : Fin h → UnitaryMatrix d) (P : CMatrix d → Prop)
    (hP : ∀ Y Z, P Y → P Z → P (blend Y Z))
    (ha : ∀ w : List (Fin h), w.length ≤ n → P (act (word U w) X))
    (hx : matrixOpNorm X ≤ 1) (hm : hsNorm X^2 < (n:ℝ)*e) :
    ∃ Y, matrixOpNorm Y ≤ 1 ∧ cost U Y ≤ e ∧ P Y := by
  induction n generalizing X with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hm
    exact False.elim ((not_lt_of_ge (sq_nonneg _)) hm)
  | succ n ih =>
    by_cases hh : cost U X ≤ e
    · exact ⟨X,hx,hh,by simpa only [nil,act_one] using ha [] (Nat.zero_le _)⟩
    obtain ⟨i,hi⟩ := choose_step (lt_of_not_ge hh)
    refine ih (X := blend X (act (U i)⁻¹ X)) ?_ (blend_op hx (by rw [act_op];exact hx)) ?_
    · intro w hw
      have k := ha (w++[i]) (by simpa using hw)
      rw [append_one,act_mul] at k
      rw [blend,act_scale,map_add]
      exact hP _ _ (ha w (hw.trans (Nat.le_succ _))) k
    rw [Nat.cast_add,Nat.cast_one] at hm
    linarith only [hm,hi]

def reach : ℕ := 2^48+1

theorem mix [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (P : CMatrix d → Prop)
    (hP : ∀ Y Z, P Y → P Z → P (blend Y Z))
    (ha : ∀ w : List (Fin h), w.length ≤ reach → P (act (word U w) X))
    (hx : matrixOpNorm X ≤ 1) :
    ∃ Y, matrixOpNorm Y ≤ 1 ∧ cost U Y ≤ (tiny 24)^2 ∧ P Y := by
  apply mix_aux U P hP ha hx
  apply lt_of_le_of_lt (pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm _).trans hx) 2)
  norm_num [tiny, reach]

end
end MIPStar.Connes.WordPush

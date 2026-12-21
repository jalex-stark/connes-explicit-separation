import Connes.WordPush.Mix
import Deprecated.Connes.CrownTuned

/-! Declarations formerly in `Connes.WordPush.Mix` that no main theorem uses. -/

/-!
# An averaging lemma preserving midpoint-closed tests

Only an upper bound for the initial squared norm is needed, so a
single orbit length works for every test on the operator unit ball.
-/
namespace MIPStar.Connes.WordPush

open Crown AltPort
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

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

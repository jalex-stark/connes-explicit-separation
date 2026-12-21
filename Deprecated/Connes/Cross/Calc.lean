import Connes.Cross.Calc
import Deprecated.Connes.ClipMeet

/-! Declarations formerly in `Connes.Cross.Calc` that no main theorem uses. -/

/-! Passing from complementary yes-no tests to involutive signs.
The sign of an active outcome is positive. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit
noncomputable section
variable {d k : ℕ} {T X Y Z : Rect d k}
  {P Q : M d} {A B : M k} {a b : ℝ}

theorem sign_other (p : IsStarProjection P) : sign p.one_sub = -sign p := by
  apply Subtype.ext
  change (sign p.one_sub).val = -(sign p).val
  rw [sign_val,sign_val]
  abel

end
end MIPStar.Connes.Cross

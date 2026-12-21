import Connes.Phase3Wing.HeddleScore
import Deprecated.Connes.Phase3Wing.HeddlePayment

/-! Declarations formerly in `Connes.Phase3Wing.HeddleScore` that no main theorem uses. -/

/-! Charge the exact squared amplification and number of questions.
No intermediate power-of-two rounding is required. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Mux Phase3Gap Crown
open Twill (Echo)
noncomputable section
variable {d k : ℕ} {X Y A B Z W : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype Z] [Fintype W]
  {T : Rect d k} {δ θ a C : ℝ} {r b : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B] in
theorem echo {m : Mask X Y} {V : Test X Y A B} {P : X → Meter A d} {Q : Y → Meter B k}
    (s : Errors m V P Q T δ) : Echo m V P Q T (283/200*δ) := by
  refine ⟨mul_nonneg (by norm_num) s.pos,?_⟩
  intro x y h f g ok b
  have z (i j : Bool) (hne : i ≠ j) :
      size (((P x).post f).P i*T*((Q y).post g).P j) ≤ δ := by
    apply s.hit x y h
    intro l t hl ht
    exact Bool.eq_false_iff.mpr (fun v => hne (hl.symm.trans ((ok l t v).trans ht)))
  exact paired _ _ _ _ s.pos (z b (!b) (by cases b <;> decide)) (z (!b) b (by cases b <;> decide))

end
end MIPStar.Connes.Phase3Wing.Heddle

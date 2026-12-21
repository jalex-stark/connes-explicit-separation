import Connes.Phase3Wing.CleanPath

/-! Dilation with distinct budgets for selectors and conditional
comparisons. Only one conditional comparison is added by the box. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Square Matrix AltPort Trit Wire
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32768
variable {d k w n m : ℕ} {T : Rect d k} {δ η : ℝ}
  {s : Plan n w} {c : Board n m} {t : Play c s T η}

theorem shadow (b : Keys t δ) (y : Fin m) (q l : K) :
    Square.Close (2*δ) (t.E y q l*T) (t.G y q l*T) := by
  have m : Square.Close (2*δ) (pick (active (t.Y y 0)) q*T) (active (t.Y y q)*T) := by
    fin_cases q
    · exact (Square.Close.refl _).mono (mul_nonneg (by norm_num) b.nonneg)
    · have a := compl (b.box y 0)
      have e := (b.box y 1).symm
      rw [show phase (c.color y) 1 = opp (phase (c.color y) 0) from
        (show ∀ j, phase j 1 = opp (phase j 0) by decide) _,Play.W,reply,pick_other] at e
      exact (a.trans e).mono (by linarith)
  have u := m.lproj (pick_mul _ (face_proj (t.Y y q) 0) l)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,face_out] at u
  exact u

end
end MIPStar.Connes.Phase3Wing.Refine

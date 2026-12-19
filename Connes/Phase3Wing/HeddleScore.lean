import Connes.Phase3Wing.HeddleRecover

/-! Charge the exact squared amplification and number of questions.
No intermediate power-of-two rounding is required. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Mux Phase3Gap Crown
open Twill (Echo)
noncomputable section
variable {d k : ℕ} {X Y A B Z W : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype Z] [Fintype W]
  {T : Rect d k} {δ θ a C : ℝ} {r b : ℕ}

def amp (r : ℕ) (a C : ℝ) := tiny r / (a*C)

theorem pos (r : ℕ) (h : 0 < a*C) : 0 ≤ amp r a C :=
  div_nonneg (tiny_pos _).le h.le

theorem scale (r : ℕ) (h : 0 < a*C) : C*(a*amp r a C) = tiny r := by
  rw [← mul_assoc,mul_comm C,amp,mul_div_cancel₀ _ h.ne']

theorem small (r : ℕ) (h : 0 < a*C) (e : δ ≤ a*C) : δ*amp r a C ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right e (pos r h)).trans
  rw [mul_comm a C,mul_assoc,scale r h]
  exact tiny_one _

theorem sum_miss {G : Game X Y Z W} (hp : 0 < G.total) (hw : G.total*(a*C)^2 ≤ 2^b)
    (ha : 0 < a*C) (hu : ∀ x y, G.w x y = 1) {D : Corr X Y Z W} (hc : D.IsProb)
    (hs : 1 - G.winProb D ≤ tiny (2*r+b)) :
    (∑ x,∑ y, missProb G D x y) ≤ (amp r a C)^2 := by
  have v := Square.all_misses hp.ne' hc
  simp only [Game.μ,hu,div_mul_eq_mul_div,one_mul,← sum_div] at v
  have z := (div_le_iff₀ hp).mp (v.trans_le hs)
  apply z.trans
  unfold amp
  rw [div_pow,le_div_iff₀ (by positivity),tiny_pow,Nat.mul_comm r 2,mul_assoc,mul_comm]
  exact (mul_le_mul_of_nonneg_right hw (tiny_pos _).le).trans (tiny_shift _ _).le

theorem capture (g : Grid X Y) (V : Test (X × I) (Y × I) A B)
    (F : X → Z → I × A) (H : Y → W → I × B)
    {G : Game X Y Z W} (hv : ∀ x y i j, G.V x y i j = g.check V x y (F x i) (H y j))
    {D : Corr X Y Z W} (hc : D.IsProb) (hp : 0 < G.total)
    (hw : G.total*(a*C)^2 ≤ 2^b) (ha : 3500 ≤ a*C) (hu : ∀ x y, G.w x y = 1)
    (hs : 1 - G.winProb D ≤ tiny (2*r+b))
    (p : X → Meter Z d) (q : Y → Meter W k)
    (hr : ∀ x y i j, size ((p x).P i * T * (q y).P j)^2 = D x y i j)
    (ht : size T = 1) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass full) V P' Q' T' (98*amp r a C) ∧
        Echo (g.pass full) V P' Q' T' (207/2*amp r a C) := by
  have h : 0 < a*C := by linarith only [ha]
  have hm := sum_miss hp hw h hu hc hs
  obtain ⟨e,⟨u⟩⟩ := Twill.initial g V F H hv hc (pos r h) hm p q hr
  exact Twill.transport e u ht (small r h ha)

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

#print axioms capture
#print axioms echo
end
end MIPStar.Connes.Phase3Wing.Heddle

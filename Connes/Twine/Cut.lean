module

public import Connes.Twine.Portion

@[expose] public section
/-! Refined transport cost. For either of the first two colors its
own selector is already preserved with the initial test error. -/
namespace MIPStar.Connes.Twine

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a b : ℝ} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q : Pin w} {i j : J} {x : I} {F : Scene g} {m n : ℕ}

def bill (i j : J) (a δ : ℝ) := if i=j then 11264*δ else a

theorem stay (h : F.Direction p x (adj x i) a) (f : F.Keeps p i) (j : J) :
    Square.Close (bill i j a δ / 2)
      (g.left (F.atPin (adj x i) j) * L (g.u p) (F.corner x))
      (L (g.u p) (F.corner x)) := by
  have e : Cross.Fixed (L (g.u p) (F.corner x)) (bill i j a δ) (F.axis (adj x i) j) := by
    by_cases ij : i = j
    · subst j
      rw [Scene.still,bill,ite_eq_left rfl]
      exact (f.local_eigen x).mono (by linarith)
    · rw [bill,ite_eq_right ij]
      exact h j
  change Cross.Fixed _ _ (Cross.sign (g.left_proj _)) at e
  have z := Square.Close.add e (Square.Close.refl (L (g.u p) (F.corner x)))
  rw [sign_L,sub_add_cancel] at z
  exact doubled z (by linarith)

def fee (i : J) (a : ℝ) := if i=2 then 2*a else a

theorem costs (i : J) (n : 0 ≤ δ) :
    bill i 0 a δ / 2 + bill i 1 a δ / 2 + 80*δ + (40*δ+40*δ) ≤
      fee i a / 2 + 5792*δ := by
  fin_cases i <;> simp (config := {decide := true}) [bill,fee] <;> linarith

theorem pass (h : F.Direction p x (adj x i) a) (f : F.Keeps p i) :
    Square.Close (fee i a / 2+5792*δ)
      (L (g.u p) (F.corner x)) (F.route p x (F.corner (adj x i))) := by
  have m := F.route_start x p
  have z := ((stay h f 1).lproj (g.left_proj (F.atPin (adj x i) 0))).trans (stay h f 0)
  have t := F.route_finish p x (adj x i)
  have j := (m.lproj (g.left_proj (F.atPin (adj x i) 1))).lproj
    (g.left_proj (F.atPin (adj x i) 0))
  exact ((z.symm.trans j).trans t).mono (by linarith only [costs (a := a) i g.nonneg])

theorem ride (h : F.Direction p x (adj x i) a)
    (t : F.Direction q (adj x i) (adj (adj x i) j) b) (e : i ≠ j)
    (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    F.Direction q x (adj x j) (fee i a+b+40000*δ) := by
  have z := F.route_norm p x (show Square.Close b _ _ from t i)
  rw [Scene.route_L,Scene.route_L] at z
  have m := Cross.Fixed.move z ((pass h u).L (g.u q))
  have w := F.on_corner x c
  rw [AtVec,L_mul,L_mul] at w
  have s := (m.move w).cancel (F.after x q (u.all (adj (adj x i) j)))
  rw [Scene.turn _ _ (Ne.symm e),Scene.still,← Scene.turn _ _ (Ne.symm e)] at s
  have y := v.local_eigen x
  rw [← Scene.still _ x] at y
  exact (Scene.from_two e s y).mono (by linarith only [g.nonneg])

#print axioms ride

end
end MIPStar.Connes.Twine

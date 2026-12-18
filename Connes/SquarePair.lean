module

public import Connes.SquareSelector

@[expose] public section
/-! SQUARES §3.2. A tested side yields agreement on the sum of two
coordinate vectors. This includes the identity sides in magic columns. -/
namespace MIPStar.Connes.Square

open Matrix ThomGame.Analysis Win
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} {i j : I}

/-- The selector of the two indicated Gray coordinates. -/
def together (i j : I) : Bits := fun a => decide (gray a = i ∨ gray a = j)

theorem Obs.split_pair (p : Obs d) (h : i ≠ j) :
    p.pick (together i j) = p.E i + p.E j := by
  apply p.ext
  intro a
  rw [pick,at_right,add_mul,together]
  by_cases a1 : gray a = i
  · have m := congrArg gray a1
    rw [gray_gray] at m
    subst a
    rw [E,E,p.ok.idem,p.ok.orth _ _ ((Function.LeftInverse.injective gray_gray).ne h.symm)]
    simp [gray_gray,bit]
  by_cases a2 : gray a = j
  · have m := congrArg gray a2
    rw [gray_gray] at m
    subst a
    rw [E,E,p.ok.idem,p.ok.orth _ _ ((Function.LeftInverse.injective gray_gray).ne h)]
    simp [gray_gray,bit]
  have w (z : I) (u : gray a ≠ z) : gray z ≠ a := by
    intro t; rw [← t,gray_gray] at u; exact u rfl
  rw [E,E,p.ok.orth _ _ (w _ a1),p.ok.orth _ _ (w _ a2)]
  simp [a1,a2,bit]

theorem Obs.pick_comm (p : Obs d) (b c : Bits) :
    (p.spin b).val * p.pick c = p.pick c * (p.spin b).val := by
  change p.eval (fun i => pm (b i)) * p.pick c = p.pick c * p.eval (fun i => pm (b i))
  rw [pick,eval_mul,eval_mul]
  exact congrArg p.eval (funext (fun _ => mul_comm _ _))

namespace Magic

variable (g : Magic T ε)

/-- Each occurrence can use a different gate unitary. Its Bob sign depends
only on the box. -/
def Pair (i j : I) (x : U d) (s : U k) :=
  Close (3*ε) (L x (g.atC i+g.atC j)) (R s (g.atC i+g.atC j))

theorem Pair.swap {g : Magic T ε} {x : U d} {s : U k}
    (h : g.Pair i j x s) : g.Pair j i x s := by
  rw [Pair,add_comm]; exact h

theorem compare_pair (h : i ≠ j) (q : Obs k) (c : Bits)
    (a : ∀ l b, together i j l ≠ c b → 32*Square.size ((g.p 0).P l*T*q.P b) ≤ ε)
    (p : Obs d) (b : Bits)
    (w : ∀ l r, c r = true → b l ≠ sign r 1 → 32*Square.size (p.P l*T*q.P r) ≤ ε) :
    g.Pair i j (p.spin b) (q.row 1) := by
  have m := select g.pos (together i j) c a
  rw [Obs.split_pair _ h,Matrix.add_mul] at m
  change Close ε (g.atC i+g.atC j) (T*q.pick c) at m
  have t := restrict_agree g.pos b (fun r => sign r 1) c w
  have eq1 : L (p.spin b) T * q.pick c = L (p.spin b) (T*q.pick c) :=
    Matrix.mul_assoc _ _ _
  have eq2 : R (q.row 1) T * q.pick c = R (q.row 1) (T*q.pick c) := by
    unfold R
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Obs.row,Obs.pick_comm]
  change Close ε (L (p.spin b) T * q.pick c) (R (q.row 1) T * q.pick c) at t
  rw [eq1,eq2] at t
  exact (((m.L _).trans t).trans (m.symm.R _)).mono (by linarith)

#print axioms compare_pair

end Magic
end
end MIPStar.Connes.Square

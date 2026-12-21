import Connes.Phase3Wing.Micro
import Connes.Phase3Wing.Seed
import Connes.Twine.Rate

/-! State anticommutation estimates on the common right projections,
valid for both signs. No final left register occurs in this statement. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Matrix AltPort Square Trit Clip Prism Cross Balance
noncomputable section
variable {d k w : ℕ} {δ ε α : ℝ} {T : Rect d k} {Q Q' : Clip.Bits w k}
  {g : Registers T Q δ} {i j : Fin w}
set_option maxHeartbeats 1050000

def Arc (T : Rect d k) (Q : Clip.Bits w k) (i j : Fin w) (α : ℝ) : Prop :=
  ∀ x y, Square.Close α (T*weight (Clip.read Q (i,x)+Clip.read Q (j,y))) T

theorem arc (h : Slide T ε (g.u (i,0)) (g.u (j,0)) true)
    (a : Q i = Q' i) (b : Q j = Q' j) (n : 480*δ+ε/2 ≤ α) : Arc T Q' i j α := by
  intro x y
  have z := (right_anti (i,x) (j,y) h).mono n
  simp only [Clip.read,a,b] at z
  exact z

theorem Arc.switch (e : Arc T Q i j α) : Arc T Q j i α := by
  intro x y
  rw [add_comm]
  exact e y x

theorem Arc.mono (e : Arc T Q i j α) (n : α ≤ ε) : Arc T Q i j ε :=
  fun x y => (e x y).mono n

#print axioms arc
end
end MIPStar.Connes.Phase3Wing.Foil

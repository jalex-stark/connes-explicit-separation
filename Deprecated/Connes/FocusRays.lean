import Connes.FocusRays
import Deprecated.Connes.FocusPaths

/-! Declarations formerly in `Connes.FocusRays` that no main theorem uses. -/

/-! FOCUS §3. Corner and mirror for each occurrence.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square.Attempt
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}

variable (s : Attempt c T ε)

variable {s}

/-- Equality on a tested side gives a genuine unitary mirror on the
common source without dividing by any Schmidt coefficient. -/
theorem Exchange.ray_step (p : s.Exchange a y i j) (u : c.Edge x y i j f) :
    Step (a+64*ε) s.Z s.Z (s.ray x i j f) (s.mirror y i j) := by
  have t := p.flip x f u.flip
  have g : s.edge x j i f = s.edge x i j f := by rw [edge,edge,plus_flip]
  rw [g] at t
  exact (((s.frame.to_zero i).comp t).comp (s.frame.from_zero j)).mono (by linarith)

theorem identity_mirror (s : Attempt c T ε) (r : J) (h : plus i j = move r) :
    Step (96*ε) s.Z s.Z 1 (s.mirror (c.Y r) i j) := by
  have t := s.frame.shift_step (plus i j) j
  rw [plus_flip i j,plus_flip (plus j i) j,plus_left,plus_flip j i,h,
    Sharp.B_move,Sharp.v,Obs.col_middle] at t
  have m := ((s.frame.to_zero i).comp t).comp (s.frame.from_zero j)
  rw [← h,Sharp.F_mul,plus_left,Sharp.F_mul,plus_self,Sharp.F_zero] at m
  exact m.mono (by linarith)

#print axioms Exchange.ray_step
#print axioms identity_mirror

section
variable {n m d k : ℕ} {ε a η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {V : U d}

variable (s : Attempt c T ε)

variable {s}

theorem Reads.mono (h : s.Reads a y i j V) (k : a ≤ η) : s.Reads η y i j V := Step.mono h k

theorem Exchange.hit (p : s.Exchange a y i j) (u : c.Edge x y i j f)
    (h : a+64*ε ≤ η) : s.Hit η x y i j f := (p.ray_step u).mono h
end

end
end MIPStar.Connes.Square.Attempt

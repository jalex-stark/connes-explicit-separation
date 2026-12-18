module

public import Connes.SquarePath

@[expose] public section
/-! LINEAR §2. Work at one fixed unnormalized corner. Products in a
gate telescope exactly. A mirror depends only on the oriented Bob side. -/
namespace MIPStar.Connes.Square.Trial

open Win
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}

variable (s : Trial c T ε)

abbrev Z := s.frame.atC 0

/-- The operator on Alice's full local space read on a directed side. -/
def ray (x : Fin n) (i j : I) (f : Bool) :=
  s.frame.F i * s.edge x i j f * s.frame.F j

/-- Bob has already been transposed, so his product is in this order. -/
def mirror (y : Fin m) (i j : I) := s.frame.B i * s.B y * s.frame.B j

theorem frame_inv (i : I) : (s.frame.B i)⁻¹ = s.frame.B i := by
  have a (r : J) : (s.frame.v 1 r)⁻¹ = s.frame.v 1 r := Obs.spin_inv _ _
  fin_cases i
  · exact inv_one
  · exact a 0
  · exact a 2
  · exact a 1

theorem mirror_inv (y : Fin m) (i j : I) : (s.mirror y i j)⁻¹ = s.mirror y j i := by
  rw [mirror,mirror,mul_inv_rev,mul_inv_rev,frame_inv,frame_inv,B_inv,mul_assoc]

theorem ray_inv (x : Fin n) (i j : I) (f : Bool) :
    (s.ray x i j f)⁻¹ = s.ray x j i f := by
  rw [ray,ray,mul_inv_rev,mul_inv_rev,Magic.F_inv,Magic.F_inv,edge_flip,mul_assoc]

theorem edge_chain (x : Fin n) (i j l : I) (f h : Bool) :
    s.edge x i j f * s.edge x j l h = s.edge x i l (f ^^ h) := by
  rw [edge,edge,edge,← twist_mul,← mul_twist,twist_xor,Obs.shift_mul,plus_chain]

theorem ray_chain (x : Fin n) (i j l : I) (f h : Bool) :
    s.ray x i j f * s.ray x j l h = s.ray x i l (f ^^ h) := by
  have a : s.frame.F j * s.frame.F j = 1 := by
    rw [Magic.F_mul,plus_self,Magic.F_zero]
  rw [ray,ray,ray,← mul_assoc,← mul_assoc,mul_assoc (_ * s.edge _ _ _ _),a,
    mul_one,mul_assoc (s.frame.F i),edge_chain]

theorem ray_cycle (x : Fin n) (i : I) (f : Bool) :
    s.ray x i i f = twist f 1 := by
  rw [ray,edge,plus_self,Obs.shift_zero,← mul_twist,mul_one,← twist_mul,Magic.F_mul,
    plus_self,Magic.F_zero]

variable {s}

/-- Equality on a tested side gives a genuine unitary mirror on the
common source without dividing by any Schmidt coefficient. -/
theorem Exchange.ray_step (p : s.Exchange a y i j) (u : c.Edge x y i j f) :
    Step (a+64*ε) s.Z s.Z (s.ray x i j f) (s.mirror y i j) := by
  have t := p.flip x f u.flip
  have g : s.edge x j i f = s.edge x i j f := by rw [edge,edge,plus_flip]
  rw [g] at t
  exact (((s.frame.to_zero i).comp t).comp (s.frame.from_zero j)).mono (by linarith)

theorem identity_mirror (s : Trial c T ε) (r : J) (h : plus i j = move r) :
    Step (96*ε) s.Z s.Z 1 (s.mirror (c.Y r) i j) := by
  have t := s.frame.shift_step (plus i j) j
  rw [plus_flip i j,plus_flip (plus j i) j,plus_left,plus_flip j i,h,
    Magic.B_move,Magic.v,Obs.col_middle] at t
  have m := ((s.frame.to_zero i).comp t).comp (s.frame.from_zero j)
  rw [← h,Magic.F_mul,plus_left,Magic.F_mul,plus_self,Magic.F_zero] at m
  exact m.mono (by linarith)

#print axioms ray_chain
#print axioms Exchange.ray_step
#print axioms identity_mirror

end
end MIPStar.Connes.Square.Trial

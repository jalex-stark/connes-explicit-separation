import Connes.FocusPaths

/-! FOCUS §3. Corner and mirror for each occurrence.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square.Attempt
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l : I} {f : Bool}

variable (s : Attempt c T ε)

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
  rw [mirror,mirror,_root_.mul_inv_rev,_root_.mul_inv_rev,frame_inv,frame_inv,B_inv,mul_assoc]

theorem ray_inv (x : Fin n) (i j : I) (f : Bool) :
    (s.ray x i j f)⁻¹ = s.ray x j i f := by
  rw [ray,ray,_root_.mul_inv_rev,_root_.mul_inv_rev,Sharp.F_inv,Sharp.F_inv,edge_flip,mul_assoc]

theorem edge_chain (x : Fin n) (i j l : I) (f h : Bool) :
    s.edge x i j f * s.edge x j l h = s.edge x i l (f ^^ h) := by
  rw [edge,edge,edge,← twist_mul,← mul_twist,twist_xor,Obs.shift_mul,plus_chain]

theorem ray_chain (x : Fin n) (i j l : I) (f h : Bool) :
    s.ray x i j f * s.ray x j l h = s.ray x i l (f ^^ h) := by
  have a : s.frame.F j * s.frame.F j = 1 := by
    rw [Sharp.F_mul,plus_self,Sharp.F_zero]
  rw [ray,ray,ray,← mul_assoc,← mul_assoc,mul_assoc (_ * s.edge _ _ _ _),a,
    mul_one,mul_assoc (s.frame.F i),edge_chain]

theorem ray_cycle (x : Fin n) (i : I) (f : Bool) :
    s.ray x i i f = twist f 1 := by
  rw [ray,edge,plus_self,Obs.shift_zero,← mul_twist,mul_one,← twist_mul,Sharp.F_mul,
    plus_self,Sharp.F_zero]

variable {s}

#print axioms ray_chain

section
variable {n m d k : ℕ} {ε a η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {V : U d}

variable (s : Attempt c T ε)

/-- The candidate V for a name is read against this oriented Bob mirror. -/
def Reads (a : ℝ) (y : Fin m) (i j : I) (V : U d) := Step a s.Z s.Z V (s.mirror y i j)

/-- Uniform-cost reading of this particular occurrence. -/
def Hit (η : ℝ) (x : Fin n) (y : Fin m) (i j : I) (f : Bool) :=
  s.Reads η y i j (s.ray x i j f)

variable {s}

theorem Reads.inv (h : s.Reads a y i j V) : s.Reads a y j i V⁻¹ := by
  have k := Step.inv h
  rw [mirror_inv] at k
  exact k

theorem Hit.flip (h : s.Hit η x y i j f) : s.Hit η x y j i f := by
  have k := Reads.inv h
  rw [ray_inv] at k
  exact k

end

end
end MIPStar.Connes.Square.Attempt

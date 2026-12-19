import Connes.FocusLinks

/-! FOCUS §3. Simultaneous products with a common mirror.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square.Attempt
open Matrix AltPort Win Finset
noncomputable section
variable {n m d k a b z w t : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l r : I} {f h o p : Bool}
  {A B C D : U d} {s : Attempt c T ε} {Z : Rect d k}

def Match (Z : Rect d k) (ε : ℝ) (a : ℕ) (A B : U d) :=
  ∃ (u : U k) (e f : ℝ), Step e Z Z A u ∧ Step f Z Z B u ∧ e+f ≤ a*ε

theorem Match.mul (u : Match Z ε a A B) (v : Match Z ε b C D) :
    Match Z ε (a+b) (A*C) (B*D) := by
  obtain ⟨u,e,f,h,k,l⟩ := u
  obtain ⟨v,g,t,p,q,r⟩ := v
  refine ⟨u*v,e+g,f+t,h.comp p,k.comp q,?_⟩
  rw [Nat.cast_add,add_mul]
  linarith only [l,r]

theorem Match.bound (u : Match Z ε a A B) (e : 0 ≤ ε) (h : a ≤ t) :
    AtVec Z (t*ε) A B := by
  obtain ⟨_,_,_,u,v,q⟩ := u
  exact (u.same v).mono (q.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) e))

theorem Hit.ticket (u : s.Hit (a*ε) x y i j f) (v : s.Rep ε b y i j A) :
    Match s.Z ε (b+a) A (s.ray x i j f) := by
  exact ⟨_,b*ε,a*ε,v,u,by rw [Nat.cast_add,add_mul]⟩

theorem ticket3 (e : 0 ≤ ε) (u : Match s.Z ε a A (s.ray x i j f))
    (v : Match s.Z ε b B (s.ray x j l h)) (g : Match s.Z ε z C (s.ray x l i o))
    (q : a+b+z ≤ t) :
    AtVec s.Z (t*ε) (A*B*C) (twist (f ^^ h ^^ o) 1) := by
  have eq := (((u.mul v).mul g).bound e q)
  rwa [ray_chain,ray_chain,ray_cycle] at eq

theorem ticket4 (e : 0 ≤ ε) (u : Match s.Z ε a A (s.ray x i j f))
    (v : Match s.Z ε b B (s.ray x j l h)) (g : Match s.Z ε z C (s.ray x l r o))
    (j' : Match s.Z ε w D (s.ray x r i p)) (q : a+b+z+w ≤ t) :
    AtVec s.Z (t*ε) (A*B*C*D) (twist (f ^^ h ^^ o ^^ p) 1) := by
  have eq := ((((u.mul v).mul g).mul j').bound e q)
  rwa [ray_chain,ray_chain,ray_chain,ray_cycle] at eq

#print axioms ticket3
#print axioms ticket4

end
end MIPStar.Connes.Square.Attempt
